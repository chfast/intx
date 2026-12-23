import IntxRV.Gen.Api.shr
import IntxRV.ApiModel
import IntxRV.Arith
import IntxRV.Call
import IntxRV.DivWords
import IntxRV.EnvM
import IntxRV.Loop
import IntxRV.Shift
/-!
# `shr()` of any number of words

The specification, from `include/intx/intx.hpp`:

```cpp
/// Right-shifts a little-endian word array x by shift bits and stores the result in r
/// of the same size. The bits shifted out of x are lost.
/// The r may be the same array as x, but must not overlap it otherwise.
/// The x may be empty. The shift must be less than 64.
/// @pre r.size() = x.size()
/// @pre shift < 64
/// @post r = x / 2^shift
/// @note FV: not proved for r that overlaps x.
constexpr void shr(std::span<uint64_t> r, std::span<const uint64_t> x, unsigned shift) noexcept
```

`shr.spec` states it for the RV64 machine code of `shr` in `IntxRV/Api.cpp` (generated in
`IntxRV/Gen/Api/`, see `IntxRV/README.md`): for any number of words, also for 0, for which the code
returns, and 1, for which it runs only the end. The code is a loop from the lowest word up, which
for the shift 0 stores the words as they are. `Reach.loop` runs it with the invariant `shrWords`:
the words of r below the word `i` shifted back are the words of x below `i`, without the bits that
x[0] loses and with the bits that x[i] loses. `shr_tail` runs the end: the top word.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
-- The goals take different simp calls.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace IntxRV.Api
open IntxRV IntxRV.Gen LeanRV64D.Functions

/-- One word of `shr()`: the sum of the words after `i + 1` words from the sum after `i` words. -/
theorem shr_step {R X L w w1 v s P : Nat} (hs : s < 64)
    (hv : v = w1 * 2 ^ (64 - s) % 2 ^ 64 + w / 2 ^ s)
    (hinv : R * 2 ^ s + L = X + P * (w % 2 ^ s)) :
    (R + P * v) * 2 ^ s + L = X + P * w + P * 2 ^ 64 * (w1 % 2 ^ s) := by
  have h := shr_word_mul w1 w s hs
  rw [← hv] at h
  calc (R + P * v) * 2 ^ s + L = (R * 2 ^ s + L) + P * (v * 2 ^ s) := by ring
    _ = X + P * (v * 2 ^ s + w % 2 ^ s) := by rw [hinv]; ring
    _ = _ := by rw [h]; ring

/-- The state of `shr()` after `i` words of x. -/
def shrWords (x : Regs) (m : Mem) (i : Nat) (x' : Regs) (m' : Mem) : Prop :=
  words m' (x.get 10#5) i * 2 ^ (x.get 14#5).toNat +
      (memWord m (x.get 12#5 + BitVec.ofNat 64 (8 * 0)).toNat).toNat % 2 ^ (x.get 14#5).toNat =
      words m (x.get 12#5) i + 2 ^ (64 * i) *
        ((memWord m (x.get 12#5 + BitVec.ofNat 64 (8 * i)).toNat).toNat % 2 ^ (x.get 14#5).toNat) ∧
    UnchangedExcept m m' (x.get 10#5) (8 * i) ∧
    x'.get 1#5 = x.get 1#5 ∧ x'.get 10#5 = x.get 10#5 ∧ x'.get 12#5 = x.get 12#5 ∧
    x'.get 13#5 = BitVec.ofNat 64 (8 * (x.get 13#5).toNat) ∧ x'.get 14#5 = x.get 14#5 ∧
    ∀ r ∈ calleeSaved, x' r = x r

/-- The registers and the memory at the head of the loop, before the word `i` of r: the pointer a1
to the word of x above it and a7 to it, the end of x in a6 and `64 - shift` in a5. -/
def shrLoop (x : Regs) (m : Mem) (k : Nat) (x' : Regs) (m' : Mem) : Prop :=
  ∃ i, i + 1 < (x.get 13#5).toNat ∧ k = (x.get 13#5).toNat - i ∧
    x'.get 11#5 = x.get 12#5 + BitVec.ofNat 64 (8 * (i + 1)) ∧
    x'.get 17#5 = x.get 10#5 + BitVec.ofNat 64 (8 * i) ∧
    x'.get 16#5 = x.get 12#5 + BitVec.ofNat 64 (8 * (x.get 13#5).toNat) ∧
    x'.get 15#5 = BitVec.signExtend 64 (64#32 - BitVec.setWidth 32 (x.get 14#5)) ∧ shrWords x m i x' m'

theorem shr_addr (a : BitVec 64) (i : Nat) :
    a + BitVec.ofNat 64 (8 * (i + 1)) + 18446744073709551608#64 = a + BitVec.ofNat 64 (8 * i) := by
  bv_omega

/-- The top word of `shr()`: with it the words of r are the quotient. -/
theorem shr_top {R X L w s P : Nat} (hL : L < 2 ^ s) (hinv : R * 2 ^ s + L = X + P * (w % 2 ^ s)) :
    R + P * (w / 2 ^ s) = (X + P * w) / 2 ^ s := by
  have h : X + P * w = L + 2 ^ s * (R + P * (w / 2 ^ s)) := by
    calc X + P * w = X + P * (w / 2 ^ s * 2 ^ s + w % 2 ^ s) := by rw [Nat.div_add_mod']
      _ = (X + P * (w % 2 ^ s)) + 2 ^ s * (P * (w / 2 ^ s)) := by ring
      _ = _ := by rw [← hinv]; ring
  rw [h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hL, Nat.zero_add]

/-- The top word and the return. -/
theorem shr_tail (base : BitVec 64) (x : Regs) (m : Mem) (hr : x.get 1#5 &&& 3 = 0)
    (hS : (x.get 14#5).toNat < 64) (h32 : (x.get 14#5).toNat % 2 ^ 32 = (x.get 14#5).toNat)
    (hrn : (x.get 11#5).toNat = (x.get 13#5).toNat)
    (hb : (x.get 10#5).toNat + 8 * (x.get 13#5).toNat ≤ 2 ^ 64)
    (hbx : (x.get 12#5).toNat + 8 * (x.get 13#5).toNat ≤ 2 ^ 64)
    (hdis : (x.get 10#5).toNat + 8 * (x.get 13#5).toNat ≤ (x.get 12#5).toNat ∨
      (x.get 12#5).toNat + 8 * (x.get 13#5).toNat ≤ (x.get 10#5).toNat)
    (i : Nat) (hi : i + 1 = (x.get 13#5).toNat) (x' : Regs) (m' : Mem)
    (h : shrWords x m i x' m') :
    Reach (shr.bufs x) shr_prog base (pcAt base 21) x' m' (x.get 1#5) (shr.post x m) := by
  obtain ⟨hw, hun, h1, h10, h12, h13, h14, hcs⟩ := h
  have hr8 : (x.get 10#5 + BitVec.ofNat 64 (8 * i)).toNat = (x.get 10#5).toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hx8 : (x.get 12#5 + BitVec.ofNat 64 (8 * i)).toNat = (x.get 12#5).toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rv_exec_cut 22
  rename_i p hp
  have hp' : p + 18446744073709551608#64 = x.get 12#5 + BitVec.ofNat 64 (8 * i) := by
    rw [hp.eq, h12, h13, ← hi, shr_addr]
  -- The top word of x.
  refine Reach.step (by decide) (by rv_fetch) ?_
  simp only [StepGoal, Nat.reduceAdd, BitVec.reduceSignExtend]
  rv_val
  refine ⟨?_, fun wx hwx => ?_⟩
  · rw [hp', shr.bufs]
    simp (disch := decide) only [Regs.eq_get x]
    exact List.mem_append_left _ (mem_bufWords (by omega))
  have hwx' : wx = memWord m (x.get 12#5 + BitVec.ofNat 64 (8 * i)).toNat := by
    rw [hwx.eq, hp', memWord_of_unchangedExcept hun _ (by rw [hx8]; omega)]
  rv_exec_cut 25
  rename_i v hv q hq
  have hq' : q + 18446744073709551608#64 = x.get 10#5 + BitVec.ofNat 64 (8 * i) := by
    rw [hq.eq, h10, h13, ← hi, shr_addr]
  have hvn : v.toNat = wx.toNat / 2 ^ (x.get 14#5).toNat := by
    rw [hv.eq, h14, Nat.mod_eq_of_lt hS, toNat_ushiftRight']
  -- The store of the top word of r.
  refine Reach.step (by decide) (by rv_fetch) ?_
  simp only [StepGoal, Nat.reduceAdd, BitVec.reduceSignExtend]
  rv_val
  refine ⟨?_, ?_⟩
  · rw [hq', shr.bufs]
    simp (disch := decide) only [Regs.eq_get x]
    exact List.mem_append_right _ (mem_bufWords (by omega))
  rv_exec_cut 0
  simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, h1, BitVec.reduceSignExtend,
    BitVec.add_zero, update_aligned hr]
  refine Reach.refl ?_
  simp only [shr.post]
  simp (disch := decide) only [Regs.eq_get x]
  rw [h32, hrn, ← hi, hq']
  refine ⟨?_, ?_, ?_⟩
  · rw [words_succ_top, words_succ_top, words_memStore_of_disjoint _ _ _ _ _ (by omega)
      (by rw [hr8]; omega), memWord_memStore_self, ← hwx', hvn]
    rw [← hwx'] at hw
    exact shr_top (Nat.mod_lt _ (Nat.two_pow_pos _)) hw
  · rw [unchangedExcept_memStore _ _ (by rw [hr8]; omega)]
    exact fun k hk => hun k (by omega)
  · intro rr hrr
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hrr
    rcases hrr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte] <;>
    exact hcs _ (by decide)

/-- The run from the start of the code to the return address in ra. -/
theorem shr.reach (base : BitVec 64) (x : Regs) (m : Mem) (hr : x.get 1#5 &&& 3 = 0)
    (hpre : shr.pre x m) :
    Reach (shr.bufs x) shr_prog base (pcAt base 0) x m (x.get 1#5) (shr.post x m) := by
  have hpre' := hpre
  simp only [shr.pre, Buf, Disjoint] at hpre'
  simp (disch := decide) only [Regs.eq_get x] at hpre'
  obtain ⟨⟨hra, hrn⟩, ⟨hxa, hxn⟩, habi, hdis, hsize, hsh⟩ := hpre'
  have h32 := (toNat_of_signExtend habi (by omega)).symm
  have hS : (x.get 14#5).toNat < 64 := by omega
  have h3 : x.get 11#5 <<< 3 = BitVec.ofNat 64 (8 * (x.get 13#5).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hsize]
    congr 1; ring
  -- Before the first word, for the registers that the code sets.
  have hstart : ∀ x' : Regs, x'.get 1#5 = x.get 1#5 → x'.get 10#5 = x.get 10#5 →
      x'.get 12#5 = x.get 12#5 → x'.get 13#5 = x.get 11#5 <<< 3 → x'.get 14#5 = x.get 14#5 →
      (∀ r ∈ calleeSaved, x' r = x r) → shrWords x m 0 x' m := by
    intro x' h1 h10 h12 h13 h14 hcs
    exact ⟨by simp [words], unchangedExcept_refl _ _ _, h1, h10, h12, by rw [h13, h3], h14, hcs⟩
  have h2 : x.get 0#5 + 2#64 = 2#64 := by
    rw [show (0#5 : BitVec 5) = 0 from rfl, Regs.get_zero]; rfl
  rv_exec_cut 13 21 26
  · -- No words: the return.
    rename_i w hw hlt h0
    have hn0 : (x.get 13#5).toNat = 0 := by rw [← hsize, h0]; rfl
    rv_exec_cut 0
    simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, BitVec.reduceSignExtend,
      BitVec.add_zero, update_aligned hr]
    refine Reach.refl ?_
    simp only [shr.post]
    simp (disch := decide) only [Regs.eq_get x]
    rw [hsize, hn0]
    refine ⟨by simp [words], unchangedExcept_refl _ _ _, ?_⟩
    intro r hr
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]
  · -- One word: the end.
    rename_i w hw hlt h0
    have hn1 : 0 + 1 = (x.get 13#5).toNat := by
      rw [h2, zopz0zI_u_eq, decide_eq_true_eq, BitVec.lt_def] at hlt
      have : (x.get 11#5).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      simp only [BitVec.reduceToNat] at hlt
      omega
    refine shr_tail base x m hr hS h32 hsize (by omega) hxn (by omega) 0 hn1 _ _ ?_
    refine hstart _ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, hw.eq]; done)
      | (intro r hr
         simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl <;>
         simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)
  rename_i w hw hge c hc e he
  have hn2 : 1 < (x.get 13#5).toNat := by
    rw [h2, zopz0zI_u_eq, decide_eq_false_iff_not, BitVec.lt_def] at hge
    simp only [BitVec.reduceToNat] at hge
    omega
  refine Reach.loop (shrLoop x m) ?_ (x.get 13#5).toNat _ _
    ⟨0, hn2, by omega, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; simp
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; rw [he.eq, hw.eq, h3]
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; exact hc.eq
  · refine hstart _ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, hw.eq]; done)
      | (intro r hr
         simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl <;>
         simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)
  intro k x' m' ⟨i, hi, hk, h11, h17, h16, h15, hW⟩ ih
  subst hk
  obtain ⟨hw', hun, h1, h10, h12, h13, h14, hcs⟩ := id hW
  have hx8 : ∀ j, j < (x.get 13#5).toNat →
      (x.get 12#5 + BitVec.ofNat 64 (8 * j)).toNat = (x.get 12#5).toNat + 8 * j := by
    intro j hj
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hr8 : (x.get 10#5 + BitVec.ofNat 64 (8 * i)).toNat = (x.get 10#5).toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hbx : ∀ j, j < (x.get 13#5).toNat →
      x.get 12#5 + BitVec.ofNat 64 (8 * j) ∈ shr.bufs x := by
    intro j hj
    rw [shr.bufs]; simp (disch := decide) only [Regs.eq_get x]
    exact List.mem_append_left _ (mem_bufWords hj)
  have hbr : x.get 10#5 + BitVec.ofNat 64 (8 * i) ∈ shr.bufs x := by
    rw [shr.bufs]; simp (disch := decide) only [Regs.eq_get x]
    exact List.mem_append_right _ (mem_bufWords (by omega))
  have hp8 : ∀ (a : BitVec 64) (j : Nat), a + BitVec.ofNat 64 (8 * j) + 8#64 =
      a + BitVec.ofNat 64 (8 * (j + 1)) := by
    intro a j
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- The store of the word i of r, for both paths, and the next word or the end.
  have hstore : ∀ x'' : Regs, shrWords x m i x'' m' → x''.get 11#5 = x'.get 11#5 →
      x''.get 17#5 = x'.get 17#5 → x''.get 16#5 = x'.get 16#5 → x''.get 15#5 = x'.get 15#5 →
      (x''.get 5#5).toNat =
        (memWord m (x.get 12#5 + BitVec.ofNat 64 (8 * (i + 1))).toNat).toNat *
            2 ^ (64 - (x.get 14#5).toNat) % 2 ^ 64 +
          (memWord m (x.get 12#5 + BitVec.ofNat 64 (8 * i)).toNat).toNat / 2 ^ (x.get 14#5).toNat →
      Reach (shr.bufs x) shr_prog base (pcAt base 9) x'' m' (x.get 1#5) (shr.post x m) := by
    intro x'' ⟨_, _, g1, g10, g12, g13, g14, gcs⟩ g11 g17 g16 g15 gv
    refine Reach.step (by decide) (by rv_fetch) ?_
    simp only [StepGoal, Nat.reduceAdd, BitVec.reduceSignExtend, BitVec.add_zero]
    refine ⟨by rw [g17, h17]; exact hbr, ?_⟩
    have hnext : ∀ y : Regs, y.get 1#5 = x''.get 1#5 → y.get 10#5 = x''.get 10#5 →
        y.get 12#5 = x''.get 12#5 → y.get 13#5 = x''.get 13#5 → y.get 14#5 = x''.get 14#5 →
        (∀ r ∈ calleeSaved, y r = x'' r) →
        shrWords x m (i + 1) y (memStore m' (x''.get 17#5).toNat (x''.get 5#5)) := by
      intro y y1 y10 y12 y13 y14 ycs
      refine ⟨?_, ?_, y1.trans g1, y10.trans g10, y12.trans g12, y13.trans g13, y14.trans g14,
        fun r hr => (ycs r hr).trans (gcs r hr)⟩
      · rw [g17, h17, words_succ_top, words_succ_top, words_memStore_of_disjoint _ _ _ _ _ (by omega)
          (by rw [hr8]; omega), memWord_memStore_self,
          show 64 * (i + 1) = 64 * i + 64 by ring, pow_add]
        exact shr_step hS gv hw'
      · rw [g17, h17, unchangedExcept_memStore _ _ (by rw [hr8]; omega)]
        exact fun k hk => hun k (by omega)
    have hlast : x''.get 11#5 + 8#64 = x''.get 16#5 ↔ i + 1 + 1 = (x.get 13#5).toNat := by
      rw [g11, g16, h11, h16, hp8]
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        omega
      · intro h; rw [h]
    rv_exec_cut 13 21
    · -- The top word.
      rename_i heq
      refine shr_tail base x m hr hS h32 hsize (by omega) hxn (by omega) (i + 1) (hlast.1 heq) _ _ ?_
      refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals first
        | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; done)
        | (intro r hr
           simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
           rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
             rfl | rfl | rfl <;>
           simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)
    · -- The next word.
      rename_i hne
      refine ih ((x.get 13#5).toNat - (i + 1)) (by omega) _ _ ⟨i + 1, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · have := mt hlast.2 hne; omega
      all_goals try simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
      · rw [g11, h11, hp8]
      · rw [g17, h17, hp8]
      · rw [g16, h16]
      · rw [g15, h15]
      · refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first
          | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; done)
          | (intro r hr
             simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
             rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
               rfl | rfl | rfl <;>
             simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)
  -- The word i of x.
  refine Reach.step (by decide) (by rv_fetch) ?_
  simp only [StepGoal, Nat.reduceAdd, BitVec.reduceSignExtend]
  refine ⟨by rw [h11, shr_addr]; exact hbx i (by omega), fun w0 hw0 => ?_⟩
  have hw0' : w0 = memWord m (x.get 12#5 + BitVec.ofNat 64 (8 * i)).toNat := by
    rw [hw0.eq, h11, shr_addr,
      memWord_of_unchangedExcept hun _ (by rw [hx8 i (by omega)]; omega)]
  have hsame : ∀ y : Regs, y.get 1#5 = x'.get 1#5 → y.get 10#5 = x'.get 10#5 →
      y.get 12#5 = x'.get 12#5 → y.get 13#5 = x'.get 13#5 → y.get 14#5 = x'.get 14#5 →
      (∀ r ∈ calleeSaved, y r = x' r) → shrWords x m i y m' :=
    fun y y1 y10 y12 y13 y14 ycs => ⟨hw', hun, y1.trans h1, y10.trans h10, y12.trans h12,
      y13.trans h13, y14.trans h14, fun r hr => (ycs r hr).trans (hcs r hr)⟩
  rv_exec_cut 9 15
  · -- The shift by 0.
    rename_i h0
    have hs0 : (x.get 14#5).toNat = 0 := by rw [← h14, h0]; rfl
    refine hstore _ (hsame _ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; done)
      | (intro r hr
         simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl <;>
         simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)
      | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
         rw [hs0, ← hw0']; simp; done)
  · -- The word i + 1 of x.
    rename_i h0
    have hs0 : 0 < (x.get 14#5).toNat := by
      rcases Nat.eq_zero_or_pos (x.get 14#5).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) (h14 ▸ h0)
      · exact h
    refine Reach.step (by decide) (by rv_fetch) ?_
    simp only [StepGoal, Nat.reduceAdd, BitVec.reduceSignExtend, BitVec.add_zero]
    rv_val
    refine ⟨by rw [h11]; exact hbx (i + 1) hi, fun w1 hw1 => ?_⟩
    have hw1' : w1 = memWord m (x.get 12#5 + BitVec.ofNat 64 (8 * (i + 1))).toNat := by
      rw [hw1.eq, h11, memWord_of_unchangedExcept hun _ (by rw [hx8 _ hi]; omega)]
    rv_exec_cut 9
    rename_i a ha b hb v hv
    refine hstore _ (hsame _ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; done)
      | (intro r hr
         simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl <;>
         simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)
      | skip
    simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    rw [← hw0', ← hw1', hv.eq, hb.eq, ha.eq, h15, h14, Nat.mod_eq_of_lt hS, subw_64_toNat _ hS,
      show (64#64 - x.get 14#5).toNat % 64 = 64 - (x.get 14#5).toNat by bv_omega,
      toNat_shl_or_shr' _ _ _ hS]

theorem shr.proof_of_decodes (hdec : shr.decodes) : shr.spec := by
  apply runsM_of_reach hdec
  intro base ret _ hr _ x m hx1 hpre
  have hx : x.get 1#5 = ret := by rw [← Regs.eq_get x (by decide)]; exact hx1
  have h := shr.reach base x m (hx ▸ hr) hpre
  rwa [pcAt_zero, hx] at h

/-- The assumptions hold for 1 word. -/
theorem shr.nonvacuous : NonVacuous shr_code shr.bufs shr.pre := by
  obtain ⟨S, val, e, -, hw⟩ := envM_exists
  refine ⟨S, val, fun i => if i = 11#5 ∨ i = 13#5 then 1#64 else ramArgs [10, 12] i, e, ?_, ?_⟩
  · simp (config := { decide := true }) only [shr.bufs, ↓reduceIte, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, bufWords, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' apply And.intro
    all_goals first
      | exact (hw _ (by decide) (by decide) (by decide)).1
      | exact (hw _ (by decide) (by decide) (by decide)).2
  · simp (config := { decide := true }) [Buf, Disjoint, shr.pre]

end IntxRV.Api

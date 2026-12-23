import IntxRV.Gen.Api.shl
import IntxRV.ApiModel
import IntxRV.Arith
import IntxRV.Call
import IntxRV.DivWords
import IntxRV.EnvM
import IntxRV.Loop
import IntxRV.Shift
/-!
# `shl()` of any number of words

The specification, from `include/intx/intx.hpp`:

```cpp
/// Left-shifts a little-endian word array x by shift bits and stores the result in r.
/// The r must have the same size as x, or one word more to also receive the bits shifted out.
/// The r may be the same array as x, but must not overlap it otherwise.
/// The x may be empty. The shift must be less than 64.
/// @pre r.size() = x.size() ∨ r.size() = x.size() + 1
/// @pre shift < 64
/// @post r = x * 2^shift % 2^(64 * r.size())
/// @note FV: not proved for r that overlaps x.
template <size_t RN, size_t XN>
constexpr void shl(
    std::span<uint64_t, RN> r, std::span<const uint64_t, XN> x, unsigned shift) noexcept
```

`shl.spec` states it for the RV64 machine code of `shl` in `IntxRV/Api.cpp`, the instance with the
spans of dynamic extent (generated in `IntxRV/Gen/Api/`, see `IntxRV/README.md`): for any number of
words, also for 0, which the code tests first. The code is a loop from the lowest word up.
`Reach.loop` runs it with the invariant `shlLoop`: the words of r below the word `i` and the bits
shifted out of them are the words of x below `i` shifted. `shl_ret` and `shl_top` run the end of
the code, without and with the additional word of r.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
-- The goals take different simp calls.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace IntxRV.Api
open IntxRV IntxRV.Gen LeanRV64D.Functions

/-- One word of `shl()`: the sum of the words after `i + 1` words from the sum after `i` words. -/
theorem shl_step {R X w l v s P : Nat} (hs : s < 64)
    (hv : v = w * 2 ^ s % 2 ^ 64 + l / 2 ^ (64 - s))
    (hinv : R + P * (l / 2 ^ (64 - s)) = X * 2 ^ s) :
    R + P * v + P * 2 ^ 64 * (w / 2 ^ (64 - s)) = (X + P * w) * 2 ^ s := by
  have h := mul_two_pow_split w s hs
  calc R + P * v + P * 2 ^ 64 * (w / 2 ^ (64 - s))
      = (R + P * (l / 2 ^ (64 - s))) +
          P * (w * 2 ^ s % 2 ^ 64 + 2 ^ 64 * (w / 2 ^ (64 - s))) := by rw [hv]; ring
    _ = _ := by rw [hinv, ← h]; ring

/-- The state of `shl()` after `i` words of x: r has the words of x shifted, without the bits
shifted out of the word below, `l`. -/
def shlWords (x : Regs) (m : Mem) (i : Nat) (l : BitVec 64) (x' : Regs) (m' : Mem) : Prop :=
  words m' (x.get 10#5) i + 2 ^ (64 * i) * (l.toNat / 2 ^ (64 - (x.get 14#5).toNat)) =
      words m (x.get 12#5) i * 2 ^ (x.get 14#5).toNat ∧
    UnchangedExcept m m' (x.get 10#5) (8 * i) ∧
    x'.get 1#5 = x.get 1#5 ∧ x'.get 10#5 = x.get 10#5 ∧ x'.get 11#5 = x.get 11#5 ∧
    x'.get 13#5 = x.get 13#5 ∧ x'.get 14#5 = x.get 14#5 ∧
    x'.get 15#5 = BitVec.ofNat 64 (8 * (x.get 13#5).toNat) ∧
    ∀ r ∈ calleeSaved, x' r = x r

/-- The registers and the memory at the head of the loop, before the word `i` of x: the pointers
a2 and t1 to the words of x and r, the end of x in a6, `~shift` in t0 and the word below in t2. -/
def shlLoop (x : Regs) (m : Mem) (k : Nat) (x' : Regs) (m' : Mem) : Prop :=
  ∃ i, i < (x.get 13#5).toNat ∧ k = (x.get 13#5).toNat - i ∧
    x'.get 12#5 = x.get 12#5 + BitVec.ofNat 64 (8 * i) ∧
    x'.get 6#5 = x.get 10#5 + BitVec.ofNat 64 (8 * i) ∧
    x'.get 16#5 = x.get 12#5 + BitVec.ofNat 64 (8 * (x.get 13#5).toNat) ∧
    x'.get 5#5 = x.get 14#5 ^^^ 18446744073709551615#64 ∧
    shlWords x m i (x'.get 7#5) x' m'

/-- The return when r has no additional word. -/
theorem shl_ret (base : BitVec 64) (x : Regs) (m : Mem) (hr : x.get 1#5 &&& 3 = 0)
    (h32 : (x.get 14#5).toNat % 2 ^ 32 = (x.get 14#5).toNat)
    (hrn : (x.get 11#5).toNat = (x.get 13#5).toNat) (l : BitVec 64) (x' : Regs) (m' : Mem)
    (h : shlWords x m (x.get 13#5).toNat l x' m') :
    Reach (shl.bufs x) shl_prog base (pcAt base 25) x' m' (x.get 1#5) (shl.post x m) := by
  obtain ⟨hw, hun, h1, h10, h11, h13, h14, h15, hcs⟩ := h
  rv_exec_cut 0
  simp (config := { decide := true }) only [h1, BitVec.reduceSignExtend, BitVec.add_zero,
    update_aligned hr]
  refine Reach.refl ?_
  simp only [shl.post]
  simp (disch := decide) only [Regs.eq_get x]
  rw [h32, hrn]
  refine ⟨?_, hun, hcs⟩
  rw [← hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (words_lt _ _ _)]

/-- The store of the additional word of r and the return. -/
theorem shl_top (base : BitVec 64) (x : Regs) (m : Mem) (hr : x.get 1#5 &&& 3 = 0)
    (hS : (x.get 14#5).toNat < 64) (h32 : (x.get 14#5).toNat % 2 ^ 32 = (x.get 14#5).toNat)
    (hrn : (x.get 11#5).toNat = (x.get 13#5).toNat + 1)
    (hb : (x.get 10#5).toNat + 8 * (x.get 11#5).toNat ≤ 2 ^ 64) (x' : Regs) (m' : Mem)
    (h : shlWords x m (x.get 13#5).toNat (x'.get 17#5) x' m') :
    Reach (shl.bufs x) shl_prog base (pcAt base 17) x' m' (x.get 1#5) (shl.post x m) := by
  obtain ⟨hw, hun, h1, h10, h11, h13, h14, h15, hcs⟩ := h
  have hr8 : (x.get 10#5 + BitVec.ofNat 64 (8 * (x.get 13#5).toNat)).toNat =
      (x.get 10#5).toNat + 8 * (x.get 13#5).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rv_exec_cut 24
  rename_i c hc t ht top htop p hp
  have hv : top.toNat = (x'.get 17#5).toNat / 2 ^ (64 - (x.get 14#5).toNat) := by
    rw [htop.eq, ht.eq, hc.eq, h14, show BitVec.setWidth 32 64#64 = 64#32 from rfl,
      subw_64_toNat _ hS]
    exact shl_top_val _ _ hS
  have hp' : p = x.get 10#5 + BitVec.ofNat 64 (8 * (x.get 13#5).toNat) := by rw [hp.eq, h10, h15]
  -- The store of the additional word.
  refine Reach.step (by decide) (by rv_fetch) ?_
  simp only [StepGoal, Nat.reduceAdd, BitVec.reduceSignExtend, BitVec.add_zero]
  rv_val
  refine ⟨?_, ?_⟩
  · rw [hp', shl.bufs]
    simp (disch := decide) only [Regs.eq_get x]
    exact List.mem_append_right _ (mem_bufWords (by omega))
  rv_exec_cut 0
  simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, h1, BitVec.reduceSignExtend,
    BitVec.add_zero, update_aligned hr]
  refine Reach.refl ?_
  simp only [shl.post]
  simp (disch := decide) only [Regs.eq_get x]
  rw [h32, hrn]
  refine ⟨?_, ?_, ?_⟩
  · have hlt := words_lt (memStore m' p.toNat top) ((x.get 13#5).toNat + 1) (x.get 10#5)
    have e : words (memStore m' p.toNat top) (x.get 10#5) ((x.get 13#5).toNat + 1) =
        words m (x.get 12#5) (x.get 13#5).toNat * 2 ^ (x.get 14#5).toNat := by
      rw [words_succ_top, words_memStore_of_disjoint _ _ _ _ _ (by omega) (by rw [hp', hr8]; omega),
        hp', memWord_memStore_self, hv, hw]
    rw [← e, Nat.mod_eq_of_lt hlt]
  · rw [unchangedExcept_memStore _ _ (by rw [hp', hr8]; omega)]
    exact fun k hk => hun k (by omega)
  · intro rr hrr
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hrr
    rcases hrr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte] <;>
    exact hcs _ (by decide)

/-- The run from the start of the code to the return address in ra. -/
theorem shl.reach (base : BitVec 64) (x : Regs) (m : Mem) (hr : x.get 1#5 &&& 3 = 0)
    (hpre : shl.pre x m) :
    Reach (shl.bufs x) shl_prog base (pcAt base 0) x m (x.get 1#5) (shl.post x m) := by
  have hpre' := hpre
  simp only [shl.pre, Buf, Disjoint] at hpre'
  simp (disch := decide) only [Regs.eq_get x] at hpre'
  obtain ⟨⟨hra, hrn⟩, ⟨hxa, hxn⟩, habi, hdis, hsize, hsh⟩ := hpre'
  have h32 := (toNat_of_signExtend habi (by omega)).symm
  have hS : (x.get 14#5).toNat < 64 := by omega
  have h3 : x.get 13#5 <<< 3 = BitVec.ofNat 64 (8 * (x.get 13#5).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    congr 1; ring
  -- Before the first word, for the registers that the code sets.
  have hstart : ∀ x' : Regs, x'.get 1#5 = x.get 1#5 → x'.get 10#5 = x.get 10#5 →
      x'.get 11#5 = x.get 11#5 → x'.get 13#5 = x.get 13#5 → x'.get 14#5 = x.get 14#5 →
      x'.get 15#5 = x.get 13#5 <<< 3 → (∀ r ∈ calleeSaved, x' r = x r) →
      shlWords x m 0 0#64 x' m := by
    intro x' h1 h10 h11 h13 h14 h15 hcs
    exact ⟨by simp [words], unchangedExcept_refl _ _ _, h1, h10, h11, h13, h14, by rw [h15, h3],
      hcs⟩
  -- The end of the code after n words of x, from the test of the additional word.
  have hend : ∀ x' m', shlWords x m (x.get 13#5).toNat (x'.get 17#5) x' m' →
      (zopz0zI_u (x.get 13#5) (x.get 11#5) = true →
        Reach (shl.bufs x) shl_prog base (pcAt base 17) x' m' (x.get 1#5) (shl.post x m)) ∧
      (zopz0zI_u (x.get 13#5) (x.get 11#5) = false →
        Reach (shl.bufs x) shl_prog base (pcAt base 25) x' m' (x.get 1#5) (shl.post x m)) := by
    intro x' m' h
    constructor <;> intro hlt
    · refine shl_top base x m hr hS h32 ?_ hrn x' m' h
      simp only [zopz0zI_u_eq, decide_eq_true_eq, BitVec.lt_def] at hlt
      omega
    · refine shl_ret base x m hr h32 ?_ _ x' m' h
      simp only [zopz0zI_u_eq, decide_eq_false_iff_not, BitVec.lt_def] at hlt
      omega
  rv_exec_cut 6 17 25
  · -- No words, with the additional word of r.
    rename_i w hw h0 hlt
    refine (hend _ _ ?_).1 hlt
    have hn0 : (x.get 13#5).toNat = 0 := by rw [h0]; rfl
    rw [hn0]
    simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    refine hstart _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, hw.eq]; done)
      | (intro r hr
         simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl <;>
         simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)
  · -- No words.
    rename_i w hw h0 hlt
    refine (hend _ _ ?_).2 hlt
    have hn0 : (x.get 13#5).toNat = 0 := by rw [h0]; rfl
    rw [hn0]
    simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    refine hstart _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, hw.eq]; done)
      | (intro r hr
         simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl <;>
         simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)
  rename_i w hw h0 e he
  refine Reach.loop (shlLoop x m) ?_ (x.get 13#5).toNat _ _
    ⟨0, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · rcases Nat.eq_zero_or_pos (x.get 13#5).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
    · exact h
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; simp
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; simp
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; rw [he.eq, hw.eq, h3]
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    refine hstart _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, hw.eq]; done)
      | (intro r hr
         simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl <;>
         simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)
  intro k x' m' ⟨i, hi, hk, h12, h6, h16, h5, hw, hun, h1, h10, h11, h13, h14, h15, hcs⟩ ih
  subst hk
  have hx8 : (x.get 12#5 + BitVec.ofNat 64 (8 * i)).toNat = (x.get 12#5).toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hr8 : (x.get 10#5 + BitVec.ofNat 64 (8 * i)).toNat = (x.get 10#5).toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hbx : x.get 12#5 + BitVec.ofNat 64 (8 * i) ∈ shl.bufs x := by
    rw [shl.bufs]; simp (disch := decide) only [Regs.eq_get x]
    exact List.mem_append_left _ (mem_bufWords hi)
  have hbr : x.get 10#5 + BitVec.ofNat 64 (8 * i) ∈ shl.bufs x := by
    rw [shl.bufs]; simp (disch := decide) only [Regs.eq_get x]
    exact List.mem_append_right _ (mem_bufWords (by omega))
  -- x[i]
  refine Reach.step (by decide) (by rv_fetch) ?_
  simp only [StepGoal, Nat.reduceAdd, BitVec.reduceSignExtend, BitVec.add_zero]
  refine ⟨by rw [h12]; exact hbx, fun wx hwx => ?_⟩
  have hwx' : wx = memWord m (x.get 12#5 + BitVec.ofNat 64 (8 * i)).toNat := by
    rw [hwx.eq, h12, memWord_of_unchangedExcept hun _ (by rw [hx8]; omega)]
  rv_exec_cut 12
  rename_i a ha b hb c hc v hv
  -- The word of r and the words after its store.
  have hvn : v.toNat = wx.toNat * 2 ^ (x.get 14#5).toNat % 2 ^ 64 +
      (x'.get 7#5).toNat / 2 ^ (64 - (x.get 14#5).toNat) := by
    rw [hv.eq, hc.eq, hb.eq, ha.eq, h5, h14, toNat_xor_allOnes_mod_64, Nat.mod_eq_of_lt hS,
      ushiftRight_one_ushiftRight _ _ hS, toNat_shl_or_shr _ _ _ hS]
  have hp8 : ∀ a : BitVec 64, a + BitVec.ofNat 64 (8 * i) + 8#64 =
      a + BitVec.ofNat 64 (8 * (i + 1)) := by
    intro a
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- The store of r[i].
  refine Reach.step (by decide) (by rv_fetch) ?_
  simp only [StepGoal, Nat.reduceAdd, BitVec.reduceSignExtend, BitVec.add_zero]
  rv_val
  refine ⟨by rw [h6]; exact hbr, ?_⟩
  have hnext : ∀ x'' : Regs, x''.get 1#5 = x'.get 1#5 → x''.get 10#5 = x'.get 10#5 →
      x''.get 11#5 = x'.get 11#5 → x''.get 13#5 = x'.get 13#5 → x''.get 14#5 = x'.get 14#5 →
      x''.get 15#5 = x'.get 15#5 → (∀ r ∈ calleeSaved, x'' r = x' r) →
      shlWords x m (i + 1) wx x'' (memStore m' (x'.get 6#5).toNat v) := by
    intro x'' g1 g10 g11 g13 g14 g15 gcs
    refine ⟨?_, ?_, g1.trans h1, g10.trans h10, g11.trans h11, g13.trans h13, g14.trans h14,
      g15.trans h15, fun r hr => (gcs r hr).trans (hcs r hr)⟩
    · rw [h6, words_succ_top, words_succ_top, words_memStore_of_disjoint _ _ _ _ _ (by omega)
        (by rw [hr8]; omega), memWord_memStore_self, ← hwx',
        show 64 * (i + 1) = 64 * i + 64 by ring, pow_add]
      exact shl_step hS hvn hw
    · rw [h6, unchangedExcept_memStore _ _ (by rw [hr8]; omega)]
      exact fun k hk => hun k (by omega)
  have hlast : x'.get 12#5 + 8#64 = x'.get 16#5 ↔ i + 1 = (x.get 13#5).toNat := by
    rw [h12, h16, hp8]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    · intro h; rw [h]
  rv_exec_cut 6 17 25
  · -- The next word.
    rename_i hne
    refine ih ((x.get 13#5).toNat - (i + 1)) (by omega) _ _ ⟨i + 1, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · have := mt hlast.2 hne; omega
    all_goals simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    · rw [h12, hp8]
    · rw [h6, hp8]
    · exact h16
    · exact h5
    · refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals first
        | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; done)
        | (intro r hr
           simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
           rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
             rfl | rfl | rfl <;>
           simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)
  · -- The last word, without the additional word of r.
    rename_i heq hge
    have hin := hlast.1 heq
    rw [h13, h11, zopz0zKzJ_u_eq, decide_eq_true_eq] at hge
    refine (hend _ _ ?_).2 (by rw [zopz0zI_u_eq, decide_eq_false_iff_not]; exact BitVec.not_lt.2 hge)
    rw [← hin]
    simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; done)
      | (intro r hr
         simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl <;>
         simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)
  · -- The last word, with the additional word of r.
    rename_i heq hge
    have hin := hlast.1 heq
    rw [h13, h11, zopz0zKzJ_u_eq, decide_eq_false_iff_not] at hge
    refine (hend _ _ ?_).1 (by rw [zopz0zI_u_eq, decide_eq_true_eq]; exact BitVec.not_le.1 hge)
    rw [← hin]
    simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; done)
      | (intro r hr
         simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl <;>
         simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]; done)

theorem shl.proof_of_decodes (hdec : shl.decodes) : shl.spec := by
  apply runsM_of_reach hdec
  intro base ret _ hr _ x m hx1 hpre
  have hx : x.get 1#5 = ret := by rw [← Regs.eq_get x (by decide)]; exact hx1
  have h := shl.reach base x m (hx ▸ hr) hpre
  rwa [pcAt_zero, hx] at h

/-- The assumptions hold for 1 word. -/
theorem shl.nonvacuous : NonVacuous shl_code shl.bufs shl.pre := by
  obtain ⟨S, val, e, -, hw⟩ := envM_exists
  refine ⟨S, val, fun i => if i = 11#5 ∨ i = 13#5 then 1#64 else ramArgs [10, 12] i, e, ?_, ?_⟩
  · simp (config := { decide := true }) only [shl.bufs, ↓reduceIte, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, bufWords, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' apply And.intro
    all_goals first
      | exact (hw _ (by decide) (by decide) (by decide)).1
      | exact (hw _ (by decide) (by decide) (by decide)).2
  · simp (config := { decide := true }) [Buf, Disjoint, shl.pre]

end IntxRV.Api

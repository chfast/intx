import IntxRV.Div512
import IntxRV.Knuth320
/-!
# The frame of `udivrem_knuth<512, 256, 3>()` and `udivrem_knuth<512, 256, 4>()`

`udivrem<512, 256>()` calls the two functions for a divisor of 3 and 4 words. They are parts of its
image: the proofs run through the call in the frame of the caller (`U512KFrame`). Both have a frame
of 144 bytes: the normalized divisor at its start, the 9 words of the shifted u at 32, and ra and s0
to s3 at its end. See `IntxRV/Div512K3.lean` and `IntxRV/Div512K4.lean`.
-/

namespace IntxRV.Api
open IntxRV IntxRV.Gen

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

/-- The frame of `udivrem_knuth<512, 256, D>()` in the frame of `udivrem<512, 256>()` after its
prologue: sp 144 bytes lower and the return address `ret` saved. The saved s0 to s3 are not needed:
the caller restores its own ones. -/
def U512KFrame (x : Regs) (m : Mem) (x' : Regs) (m' : Mem) (ret : BitVec 64) : Prop :=
  (∃ x0, U512Frame x m x0 m' ∧
    ∀ r ∈ calleeSaved, r ∉ [2#5, 8#5, 9#5, 18#5, 19#5, 20#5] → x'.get r = x0.get r) ∧
  x'.get 2#5 = x.get 2#5 + 18446744073709551424#64 ∧
  memWord m' (x.get 2#5 + 18446744073709551560#64).toNat = ret

/-- The frame after a change of the memory only in the result and below the saved registers. -/
theorem U512KFrame.mem {x : Regs} {m : Mem} {x' : Regs} {m1 m2 : Mem} {ret : BitVec 64}
    (hF : U512KFrame x m x' m1 ret) (hpre : udivrem_512_256.pre x m)
    (h : UnchangedExcept2 m1 m2 (x.get 10#5) 96 (x.get 2#5 - 272#64) 184) :
    U512KFrame x m x' m2 ret := by
  have hpre0 := hpre
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn⟩, -, -, -, -, ⟨hsa, hsn⟩, -, -, hdsr⟩ := hpre
  obtain ⟨⟨x0, hx0, hcs⟩, h2, hret⟩ := hF
  refine ⟨⟨x0, U512Frame.mem hx0 hpre0 fun k ha hb => h k ha (by omega), hcs⟩, h2, ?_⟩
  rw [memWord_of_unchangedExcept2 h _ (by bv_omega) (by bv_omega)]; exact hret

/-- The frame after a call, which keeps the callee-saved registers. -/
theorem U512KFrame.callee {x : Regs} {m : Mem} {x' x3 : Regs} {m' : Mem} {ret : BitVec 64}
    (hF : U512KFrame x m x' m' ret) (h2 : x3.get 2#5 = x'.get 2#5)
    (hcs : ∀ r ∈ calleeSaved, r ∉ [2#5, 8#5, 9#5, 18#5, 19#5, 20#5] → x3.get r = x'.get r) :
    U512KFrame x m x3 m' ret := by
  obtain ⟨⟨x0, hx0, hcs0⟩, h20, hret⟩ := hF
  exact ⟨⟨x0, hx0, fun r hr hn => (hcs r hr hn).trans (hcs0 r hr hn)⟩, h2.trans h20, hret⟩

/-- The frame of the caller after the return. -/
theorem U512KFrame.ret {x : Regs} {m : Mem} {x' x3 : Regs} {m' : Mem} {ret : BitVec 64}
    (hF : U512KFrame x m x' m' ret) (h2 : x3.get 2#5 = x.get 2#5 + 18446744073709551568#64)
    (hcs : ∀ r ∈ calleeSaved, r ∉ [2#5, 8#5, 9#5, 18#5, 19#5, 20#5] → x3.get r = x'.get r) :
    U512Frame x m x3 m' := by
  obtain ⟨⟨x0, hx0, hcs0⟩, -, -⟩ := hF
  exact U512Frame.regs hx0 (h2.trans hx0.1.symm) fun r hr hn => (hcs r hr hn).trans (hcs0 r hr hn)

/-- The 9 words of u shifted left. -/
theorem u512_unw (m ms : Mem) (u unp : BitVec 64) (s : Nat) (hs : s < 64)
    (hw : ∀ i, i < 8 → (memWord ms (unp + BitVec.ofNat 64 (8 * i)).toNat).toNat =
      (memWord m (u + BitVec.ofNat 64 (8 * i)).toNat).toNat * 2 ^ s % 2 ^ 64 +
        (if i = 0 then 0 else
          (memWord m (u + BitVec.ofNat 64 (8 * (i - 1))).toNat).toNat / 2 ^ (64 - s)))
    (h8 : (memWord ms (unp + BitVec.ofNat 64 (8 * 8)).toNat).toNat =
      (memWord m (u + BitVec.ofNat 64 (8 * 7)).toNat).toNat / 2 ^ (64 - s)) :
    words ms unp 9 = words m u 8 * 2 ^ s := by
  have h := words_shl m ms u unp s hs 8 hw
  rw [if_neg (by omega), show 8 - 1 = 7 from rfl] at h
  rw [show (9 : Nat) = 8 + 1 from rfl, words_succ_top, h8, ← h]

/-- A word of the remainder shifted right by `s > 0` as the code computes it. -/
theorem funnel_shr64_val (a b : BitVec 64) (s : Nat) (hs0 : 0 < s) (hs : s < 64) :
    ((b <<< ((64#64 - BitVec.ofNat 64 s).toNat % 64)) |||
      (a >>> ((BitVec.ofNat 64 s).toNat % 64))).toNat =
      b.toNat * 2 ^ (64 - s) % 2 ^ 64 + a.toNat / 2 ^ s := by
  have h1 : (64#64 - BitVec.ofNat 64 s).toNat % 64 = 64 - s := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have h2 : (BitVec.ofNat 64 s).toNat % 64 = s := by rw [BitVec.toNat_ofNat]; omega
  rw [h1, h2, toNat_shl_or_shr' a b s hs]

/-- A word of the remainder for the shift 0, in the form of `funnel_shr64_val`. -/
theorem funnel_shr64_zero (a b : BitVec 64) :
    a.toNat = b.toNat * 2 ^ (64 - 0) % 2 ^ 64 + a.toNat / 2 ^ 0 := by simp

end IntxRV.Api

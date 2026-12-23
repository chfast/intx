import IntxRV.Div512K
import IntxRV.Api.udivrem_knuth_normalized_3
/-!
# The path of `udivrem<512, 256>()` for a divisor of 3 words

For 2^128 ≤ v < 2^192 (`u512_k3`) the function calls `udivrem_knuth<512, 256, 3>()`: the result is
zeroed by `memset()`, the divisor and u are shifted left by the count of the leading zeros of v[2]
into the stack; the code counts the words to divide, stores 0 to the top quotient word and calls
`udivrem_knuth_normalized<3>()` (`u512_k3_div`), and shifts the remainder back (`u512_k3_rem`,
`u512_k3_end`). See `IntxRV/Div512K.lean`.
-/

namespace IntxRV.Api
open IntxRV IntxRV.Gen

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

variable {hi0 hi1 hi2 hi3 : BitVec 20} {lo0 lo1 lo2 lo3 : BitVec 12} {T : BitVec 64}

set_option hygiene false in
local notation "P512" => udivrem_512_256_progAt hi0 lo0 hi1 lo1 hi2 lo2 hi3 lo3

/-- The end of the 3-word Knuth division from 295: the last word of the remainder, the
restore of the registers and the return to `udivrem<512, 256>()`. -/
theorem u512_k3_end {D : List (BitVec 64)} (base : BitVec 64) (x : Regs) (m : Mem)
    (hb3 : base &&& 3 = 0) (hr : x.get 1#5 &&& 3 = 0) (hpre : udivrem_512_256.pre x m)
    (x7 : Regs) (m7 : Mem) (hF : U512KFrame x m x7 m7 (pcAt base 127)) (s : Nat) (hs : s < 64)
    (h8 : x7.get 8#5 = x.get 10#5) (h19 : x7.get 19#5 = BitVec.ofNat 64 s)
    (r1 w2 : BitVec 64) (h10 : x7.get 10#5 = r1) (h11 : x7.get 11#5 = w2)
    (hq : words m7 (x.get 10#5) 8 = words m (x.get 11#5) 8 / words m (x.get 12#5) 4)
    (hV0 : words m (x.get 12#5) 4 ≠ 0)
    (hrem : (memWord m7 (x.get 10#5 + 64#64).toNat).toNat + 2 ^ 64 *
      (r1.toNat + 2 ^ 64 *
      (w2.toNat / 2 ^ s)) =
      words m (x.get 11#5) 8 % words m (x.get 12#5) 4)
    (hz : memWord m7 (x.get 10#5 + 88#64).toNat = 0#64) :
    Reach (u512Bufs x D) P512 base (pcAt base 295) x7 m7 (x.get 1#5)
      (udivrem_512_256.post x m) := by
  have hpre0 := hpre
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn⟩, ⟨hua, hun⟩, ⟨hva, hvn⟩, hdru, hdrv, ⟨hsa, hsn⟩, hdsu, hdsv, hdsr⟩ := hpre
  have hsv : (BitVec.ofNat 64 s).toNat = s := by rw [BitVec.toNat_ofNat]; omega
  have h2 := hF.2.1
  have hret := hF.2.2
  rw [← regs_set_of_get' (by decide) h2, ← regs_set_of_get' (by decide) h8,
    ← regs_set_of_get' (by decide) h19, ← regs_set_of_get' (by decide) h10,
    ← regs_set_of_get' (by decide) h11]
  rv_exec_cut 131
  rv_subst
  try simp (disch := first | bv_omega | fail) only [memWord_memStore_of_ne]
  rw [hret]
  simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, BitVec.reduceSignExtend,
    BitVec.add_zero]
  rw [update_aligned (pcAt_aligned hb3 127)]
  rv_exec_cut 131
  refine u512_epi base x m hr _ _ (U512KFrame.ret (U512KFrame.mem hF hpre0 ?_) ?_ ?_) ?_ ?_
  · simp (disch := first | bv_omega | fail) only [unchangedExcept2_memStore]
    exact unchangedExcept2_refl _ _ _ _ _
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  · u512_cs
  · rw [words_memStore_of_disjoint _ _ _ _ _ (by omega) (by bv_omega),
      words_memStore_of_disjoint _ _ _ _ _ (by omega) (by bv_omega), hq]
  · rw [if_neg hV0, ← hrem]
    simp only [words, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero,
      Nat.add_zero]
    simp (disch := first | bv_omega | fail) only [memWord_memStore_self, memWord_memStore_of_ne]
    rw [toNat_ushiftRight', hsv, Nat.mod_eq_of_lt hs, hz]
    simp

/-- The shift right of the remainder of 3 words from 279, after the call of
`udivrem_knuth_normalized<3>()`. -/
theorem u512_k3_rem {D : List (BitVec 64)} (base : BitVec 64) (x : Regs) (m : Mem)
    (hb3 : base &&& 3 = 0) (hr : x.get 1#5 &&& 3 = 0) (hpre : udivrem_512_256.pre x m)
    (x7 : Regs) (m7 : Mem) (hF : U512KFrame x m x7 m7 (pcAt base 127)) (s : Nat) (hs : s < 64)
    (h8 : x7.get 8#5 = x.get 10#5) (h19 : x7.get 19#5 = BitVec.ofNat 64 s)
    (hq : words m7 (x.get 10#5) 8 = words m (x.get 11#5) 8 / words m (x.get 12#5) 4)
    (hV0 : words m (x.get 12#5) 4 ≠ 0)
    (hrn : words m7 (x.get 2#5 + 18446744073709551456#64) 3 =
      words m (x.get 11#5) 8 % words m (x.get 12#5) 4 * 2 ^ s)
    (hz : memWord m7 (x.get 10#5 + 88#64).toNat = 0#64) :
    Reach (u512Bufs x D) P512 base (pcAt base 279) x7 m7 (x.get 1#5)
      (udivrem_512_256.post x m) := by
  have hpre0 := hpre
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn'⟩, ⟨hua, hun⟩, ⟨hva, hvn⟩, hdru, hdrv, ⟨hsa, hsn⟩, hdsu, hdsv, hdsr⟩ := hpre
  have h2 := hF.2.1
  obtain ⟨w0, hw0⟩ : ∃ w, w = memWord m7 (x.get 2#5 + 18446744073709551456#64).toNat := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w, w = memWord m7 (x.get 2#5 + 18446744073709551464#64).toNat := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w, w = memWord m7 (x.get 2#5 + 18446744073709551472#64).toNat := ⟨_, rfl⟩
  have hu : words m7 (x.get 2#5 + 18446744073709551456#64) 3 = w0.toNat + 2 ^ 64 *
      (w1.toNat + 2 ^ 64 *
      (w2.toNat)) := by
    rw [hw0, hw1, hw2]
    simp only [words, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero,
      Nat.add_zero]
  have e := shr_val3 w0.toNat w1.toNat w2.toNat s hs
  rw [← hu, hrn, Nat.mul_div_cancel _ (Nat.two_pow_pos s)] at e
  rw [← regs_set_of_get' (by decide) h2, ← regs_set_of_get' (by decide) h8,
    ← regs_set_of_get' (by decide) h19]
  rv_exec_cut 295
  all_goals rv_subst
  all_goals simp only [← hw0, ← hw1, ← hw2]
  all_goals simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte,
    BitVec.reduceSignExtend]
  · -- s = 0
    rv_get hS0 : BitVec.ofNat 64 s = 0#64
    have hs0 : s = 0 := by
      have := congrArg BitVec.toNat hS0; rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hs0
    refine u512_k3_end base x m hb3 hr hpre0 _ _ (U512KFrame.callee (U512KFrame.mem hF hpre0 ?_)
      ?_ ?_) 0 hs ?_ ?_ w1 w2 ?_ ?_ ?_ hV0 ?_ ?_
    · simp (disch := first | bv_omega | fail) only [unchangedExcept2_memStore]
      exact unchangedExcept2_refl _ _ _ _ _
    · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
      exact h2.symm
    · u512_cs
    all_goals try (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; done)
    · rw [words_memStore_of_disjoint _ _ _ _ _ (by omega) (by bv_omega)]; exact hq
    · simp (disch := first | bv_omega | fail) only [memWord_memStore_self, memWord_memStore_of_ne]
      have z0 := funnel_shr64_zero w0 w1
      have z1 := funnel_shr64_zero w1 w2
      simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero] at e z0 z1 ⊢
      omega
    · rw [memWord_memStore_of_ne _ _ _ _ (by bv_omega)]; exact hz
  · -- s ≠ 0
    rv_get hS0 : ¬BitVec.ofNat 64 s = 0#64
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; exact absurd rfl hS0
      · exact h
    refine u512_k3_end base x m hb3 hr hpre0 _ _ (U512KFrame.callee (U512KFrame.mem hF hpre0 ?_)
      ?_ ?_) s hs ?_ ?_
      (w2 <<< ((64#64 - BitVec.ofNat 64 s).toNat % 64) |||
        w1 >>> ((BitVec.ofNat 64 s).toNat % 64)) w2
      ?_ ?_ ?_ hV0 ?_ ?_
    · simp (disch := first | bv_omega | fail) only [unchangedExcept2_memStore]
      exact unchangedExcept2_refl _ _ _ _ _
    · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
      exact h2.symm
    · u512_cs
    all_goals try (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; done)
    · rw [words_memStore_of_disjoint _ _ _ _ _ (by omega) (by bv_omega)]; exact hq
    · simp (disch := first | bv_omega | fail) only [memWord_memStore_self, memWord_memStore_of_ne]
      rw [funnel_shr64_val _ _ s hs0 hs,
        funnel_shr64_val _ _ s hs0 hs, ← e]
      omega
    · rw [memWord_memStore_of_ne _ _ _ _ (by bv_omega)]; exact hz

/-- The path of the 3-word Knuth division from 268, after the shift of v and u: the words to
divide and the call of `udivrem_knuth_normalized<3>()`. -/
theorem u512_k3_div {D : List (BitVec 64)} (base : BitVec 64) (x : Regs) (m : Mem)
    (hb3 : base &&& 3 = 0) (hr : x.get 1#5 &&& 3 = 0) (hpre : udivrem_512_256.pre x m)
    (hw : T.toNat + 8 * 256 ≤ 2 ^ 64)
    (hTr : (x.get 10#5).toNat + 96 ≤ T.toNat ∨ T.toNat + 8 * 256 ≤ (x.get 10#5).toNat)
    (hTs : (x.get 2#5 - 272#64).toNat + 272 ≤ T.toNat ∨
      T.toNat + 8 * 256 ≤ (x.get 2#5 - 272#64).toNat)
    (hhold : HoldsData m T reciprocal_2by1_image_data) (hD : ∀ a ∈ bufWords T 256, a ∈ D)
    (hT2 : pcAt (pcAt base 986) 12 + ((hi2 ++ 0x000#12).signExtend 64 + lo2.signExtend 64) = T)
    (m' : Mem) (x5 : Regs) (m5 : Mem) (hF : U512KFrame x m x5 m5 (pcAt base 127))
    (hm5 : UnchangedExcept (IntxRV.memFill m' (x.get 10#5).toNat 0#8 96) m5
      (x.get 2#5 + 18446744073709551424#64) 104)
    (mm : Nat) (hmm1 : 1 ≤ mm) (hmm8 : mm ≤ 8) (hum : words m (x.get 11#5) 8 < 2 ^ (64 * mm))
    (s : Nat) (hs : s < 64)
    (h8 : x5.get 8#5 = x.get 10#5) (h9 : x5.get 9#5 = BitVec.ofNat 64 mm)
    (h10 : x5.get 10#5 = memWord m (x.get 12#5 + 16#64).toNat)
    (h12 : x5.get 12#5 = BitVec.ofNat 64 mm <<< 3)
    (h18 : x5.get 18#5 = x.get 11#5 + BitVec.ofNat 64 mm <<< 3)
    (h19 : x5.get 19#5 = BitVec.ofNat 64 s)
    (hv3 : memWord m (x.get 12#5 + 24#64).toNat = 0#64)
    (hvt : memWord m (x.get 12#5 + 16#64).toNat ≠ 0)
    (hdn : words m5 (x.get 2#5 + 18446744073709551424#64) 3 = words m (x.get 12#5) 3 * 2 ^ s)
    (hdn63 : 2 ^ 191 ≤ words m (x.get 12#5) 3 * 2 ^ s)
    (hdn64 : (memWord m (x.get 12#5 + 16#64).toNat).toNat * 2 ^ s < 2 ^ 64)
    (hshl : words m5 (x.get 2#5 + 18446744073709551456#64) 9 = words m (x.get 11#5) 8 * 2 ^ s)
    (hnum : 3 < mm + if (memWord m (x.get 12#5 + 16#64).toNat).toNat ≤
      (memWord m (x.get 11#5 + BitVec.ofNat 64 (8 * (mm - 1))).toNat).toNat then 1 else 0) :
    Reach (u512Bufs x D) P512 base (pcAt base 268) x5 m5 (x.get 1#5)
      (udivrem_512_256.post x m) := by
  -- `omega` and `subst_vars` do not see the address of the table.
  replace hT2 := PLift.up hT2
  have hpre0 := hpre
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn⟩, ⟨hua, hun⟩, ⟨hva, hvn⟩, hdru, hdrv, ⟨hsa, hsn⟩, hdsu, hdsv, hdsr⟩ := hpre
  have h2 := hF.2.1
  obtain ⟨x0, hx0, -⟩ := hF.1
  have hu' := hx0.memWord_u hpre0 (BitVec.ofNat 64 (8 * (mm - 1)))
    (by rw [BitVec.toNat_ofNat]; omega)
  have hua' : x.get 11#5 + (BitVec.ofNat 64 mm <<< 3 + 18446744073709551608#64) =
      x.get 11#5 + BitVec.ofNat 64 (8 * (mm - 1)) := by bv_omega
  rw [← regs_set_of_get' (by decide) h2, ← regs_set_of_get' (by decide) h8,
    ← regs_set_of_get' (by decide) h9, ← regs_set_of_get' (by decide) h10,
    ← regs_set_of_get' (by decide) h12, ← regs_set_of_get' (by decide) h18,
    ← regs_set_of_get' (by decide) h19]
  -- The top word u[mm - 1] of u.
  refine Reach.step (by decide) (by rv_fetch) ?_
  simp only [StepGoal, Nat.reduceAdd]
  rv_val
  try simp only [BitVec.add_assoc]
  rw [hua']
  refine ⟨by simp only [u512Bufs, List.mem_append]
             exact Or.inl (Or.inl (Or.inl (Or.inl (mem_bufWords (by omega))))), fun wa hwa => ?_⟩
  rw [hu'] at hwa
  rv_subst
  rv_exec_cut 273
  rv_subst
  -- The store of 0 to q[mm - 3].
  have hmmn : 3 ≤ mm := by split_ifs at hnum <;> omega
  have hqa : x.get 10#5 + (BitVec.ofNat 64 mm <<< 3 + 18446744073709551592#64) =
      x.get 10#5 + BitVec.ofNat 64 (8 * (mm - 3)) := by bv_omega
  refine Reach.step (by decide) (by rv_fetch) ?_
  simp only [StepGoal, Nat.reduceAdd]
  rv_val
  try simp only [BitVec.add_assoc]
  rw [hqa]
  refine ⟨by simp only [u512Bufs, List.mem_append]
             exact Or.inl (Or.inl (Or.inr (mem_bufWords (by omega)))), ?_⟩
  rv_exec_cut 986
  try simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, BitVec.reduceSignExtend]
  rw [show pcAt base 277 + 4096#64 + 18446744073709550356#64 = pcAt base 986 by
      simp only [pcAt]; bv_omega,
    update_aligned (pcAt_aligned hb3 _)]
  -- The words to divide.
  have hLn := num_toNat mm (by omega)
    (memWord m (x.get 11#5 + BitVec.ofNat 64 (8 * (mm - 1))).toNat)
    (memWord m (x.get 12#5 + 16#64).toNat)
  generalize hL : BitVec.ofNat 64 mm +
    ((if memWord m (x.get 11#5 + BitVec.ofNat 64 (8 * (mm - 1))).toNat <
      memWord m (x.get 12#5 + 16#64).toNat then 1#64 else 0#64) ^^^ 1#64) = L at hLn ⊢
  generalize hul : (mm + if (memWord m (x.get 12#5 + 16#64).toNat).toNat ≤
      (memWord m (x.get 11#5 + BitVec.ofNat 64 (8 * (mm - 1))).toNat).toNat then 1 else 0) = ulen
    at hLn hnum
  have hl9 : ulen ≤ 9 := by rw [← hul]; split_ifs <;> omega
  -- The normalized numerator and divisor in the memory of the call.
  have hm7 := unchangedExcept_memFill_memStore_zero hm5
    (x.get 10#5 + BitVec.ofNat 64 (8 * (mm - 3))).toNat (by bv_omega)
  generalize hM7 : memStore m5 (x.get 10#5 + BitVec.ofNat 64 (8 * (mm - 3))).toNat 0#64 = M7
    at hm7 ⊢
  have hdn7 : words M7 (x.get 2#5 + 18446744073709551424#64) 3 =
      words m (x.get 12#5) 3 * 2 ^ s := by
    rw [← hM7, words_memStore_of_disjoint _ _ _ _ _ (by bv_omega) (by bv_omega), hdn]
  have hU := words_lt m 8 (x.get 11#5)
  have hun7 : words M7 (x.get 2#5 + 18446744073709551456#64) 9 =
      words m (x.get 11#5) 8 * 2 ^ s := by
    rw [← hM7, words_memStore_of_disjoint _ _ _ _ _ (by bv_omega) (by bv_omega), hshl]
  have hwn : words m (x.get 12#5) 3 = (memWord m (x.get 12#5).toNat).toNat + 2 ^ 64 *
      ((memWord m (x.get 12#5 + 8#64).toNat).toNat + 2 ^ 64 *
      ((memWord m (x.get 12#5 + 16#64).toNat).toNat)) := by
    simp only [words, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero,
      Nat.add_zero]
  have hv0l := (memWord m (x.get 12#5).toNat).isLt
  have hv1l := (memWord m (x.get 12#5 + 8#64).toNat).isLt
  have hv2l := (memWord m (x.get 12#5 + 16#64).toNat).isLt
  have hb0 : 0 < (memWord m (x.get 12#5 + 16#64).toNat).toNat := by
    rcases Nat.eq_zero_or_pos (memWord m (x.get 12#5 + 16#64).toNat).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hvt
    · exact h
  have hVb : (memWord m (x.get 12#5 + 16#64).toNat).toNat * 2 ^ (64 * (3 - 1)) ≤
      words m (x.get 12#5) 3 := by rw [hwn]; norm_num; omega
  have hVs : words m (x.get 12#5) 3 * 2 ^ s < 2 ^ (64 * 3) :=
    norm_top_lt (k := 2) (by rw [hwn]; omega) hdn64 hs
  obtain ⟨hUs, hUq⟩ := knuth_ulen (n := 3) hmm1 (by norm_num) (BitVec.isLt _)
    (words_top_bound m _ mm hmm1 hmm8 hum) hVb hVs hs hb0 hul.symm hnum
  have hunl : words M7 (x.get 2#5 + 18446744073709551456#64) ulen =
      words m (x.get 11#5) 8 * 2 ^ s := by
    have hs9 := words_split M7 ulen (9 - ulen) (x.get 2#5 + 18446744073709551456#64)
    rw [show ulen + (9 - ulen) = 9 by omega, hun7] at hs9
    exact lo_of_lt hs9 hUs
  have hFM : U512KFrame x m x5 M7 (pcAt base 127) := by
    refine U512KFrame.mem hF hpre0 ?_
    rw [← hM7]
    simp (disch := first | bv_omega | fail) only [unchangedExcept2_memStore]
    exact unchangedExcept2_refl _ _ _ _ _
  have hsp : (x.get 2#5 + 18446744073709551424#64) - 80#64 = x.get 2#5 - 272#64 := by bv_omega
  refine Reach.call_sub (r := 279)
    udivrem_512_256_progAt_udivrem_knuth_normalized_3_in
    (by rw [udivrem_512_256_progAt_length]; decide)
    (udivrem_knuth_normalized_3.reach hi2 lo2 (pcAt base 986) T _ M7 (pcAt_aligned hb3 986)
      hT2.down hw ?_ ?_ ?_ ?_) ?_ ?_ ?_
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    exact pcAt_aligned hb3 279
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    rw [hsp]
    omega
  · obtain ⟨x0, hx0, -⟩ := hFM.1
    exact hx0.holdsData hw hTr hTs hhold
  · simp only [udivrem_knuth_normalized_3.pre, Buf, Disjoint]
    simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]
    rw [hLn, hdn7, hunl, hsp]
    refine ⟨⟨by bv_omega, by bv_omega⟩, ⟨by bv_omega, by bv_omega⟩, ⟨by bv_omega, by bv_omega⟩,
      by bv_omega, by bv_omega, by bv_omega, ⟨hsa, by omega⟩, by bv_omega, by bv_omega,
      by bv_omega, trivial, hnum, ?_, hUq⟩
    rw [show 64 * 3 - 1 = 191 from rfl]; exact hdn63
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  · intro a ha
    simp only [udivrem_knuth_normalized_3.bufs] at ha
    simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte] at ha
    rw [hLn, hsp] at ha
    simp only [List.mem_append] at ha ⊢
    rcases ha with (((h | h) | h) | h) | h
    · rw [show (x.get 2#5 + 18446744073709551424#64) = x.get 2#5 - 272#64 +
        BitVec.ofNat 64 (8 * 10) by bv_omega] at h
      exact Or.inl (Or.inr (mem_bufWords_of_offset (by norm_num) h))
    · exact Or.inl (Or.inl (Or.inr (mem_bufWords_of_le (by omega) h)))
    · rw [show (x.get 2#5 + 18446744073709551456#64) = x.get 2#5 - 272#64 +
        BitVec.ofNat 64 (8 * 14) by bv_omega] at h
      exact Or.inl (Or.inr (mem_bufWords_of_offset (by omega) h))
    · exact Or.inl (Or.inr (mem_bufWords_of_le (by norm_num) h))
    · exact Or.inr (hD _ h)
  · intro x7 m7 hpost
    obtain ⟨hq, hrm, hunc, hsaved⟩ := hpost
    simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte] at hq hrm hunc
    rw [hLn] at hq hrm hunc
    rw [hunl, hdn7, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos s)] at hq
    rw [hunl, hdn7, Nat.mul_mod_mul_right] at hrm
    have hF7 : U512KFrame x m x7 m7 (pcAt base 127) := by
      refine U512KFrame.callee (x' := x5) (U512KFrame.mem hFM hpre0 ?_) ?_ ?_
      · intro k hka hkb
        exact hunc k (by omega) (by bv_omega) (by bv_omega)
      · rw [get_of_calleeSaved hsaved (by decide)]
        simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
        exact h2.symm
      · u512_cs' hsaved
    have h87 : x7.get 8#5 = x.get 10#5 := by
      rw [get_of_calleeSaved hsaved (by decide)]
      simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    have h197 : x7.get 19#5 = BitVec.ofNat 64 s := by
      rw [get_of_calleeSaved hsaved (by decide)]
      simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    -- The memory outside q, u and the frame: the zero result of `memset()`.
    have hres7 : UnchangedExcept2 (IntxRV.memFill m' (x.get 10#5).toNat 0#8 96) m7 (x.get 10#5)
        (8 * (ulen - 3)) (x.get 2#5 - 272#64) 272 :=
      unchangedExcept2_comp hm7 (by bv_omega)
        (unchangedExcept2_of_3 _ _ hunc (by bv_omega) (by bv_omega))
    have hb : (x.get 10#5).toNat + 96 ≤ (x.get 2#5 - 272#64).toNat ∨
        (x.get 2#5 - 272#64).toNat + 272 ≤ (x.get 10#5).toNat := by omega
    -- The 3 words of the normalized remainder.
    have hrn' : words m7 (x.get 2#5 + 18446744073709551456#64) 3 =
        words m (x.get 11#5) 8 % words m (x.get 12#5) 3 * 2 ^ s := by
      have hsn := words_split m7 3 (ulen - 3) (x.get 2#5 + 18446744073709551456#64)
      rw [show 3 + (ulen - 3) = ulen by omega] at hsn
      rw [← hrm, hsn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (words_lt _ _ _)]
    have hv4 : words m (x.get 12#5) 4 = words m (x.get 12#5) 3 := by
      have h := words_split m 3 1 (x.get 12#5)
      rw [show 3 + 1 = 4 from rfl] at h
      have h1 : words m (x.get 12#5 + 24#64) 1 = 0 := by
        simp only [words, hv3, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero]
      rw [h, show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl, h1, Nat.mul_zero, Nat.add_zero]
    have hz := u512_res_zero m' m7 hpre0 (ulen - 3) hres7 hb 11 1 (by omega) (by omega)
    rw [show BitVec.ofNat 64 (8 * 11) = 88#64 from rfl] at hz
    simp only [words, Nat.mul_zero, Nat.add_zero] at hz
    exact u512_k3_rem base x m hb3 hr hpre0 x7 m7 hF7 s hs h87 h197
      (by rw [u512_quot_words m' m7 hpre0 (ulen - 3) (by omega) hres7 hb, hq, hv4])
      (by rw [hv4, hwn]; omega) (by rw [hrn', hv4])
      (BitVec.eq_of_toNat_eq (by simpa using hz))

/-- The path of `udivrem<512, 256>()` for a divisor of 3 words from 124: the call of
`udivrem_knuth<512, 256, 3>()`, `memset()` of the result and the shift of v and u. -/
theorem u512_k3 {D : List (BitVec 64)} (base : BitVec 64) (x : Regs) (m : Mem)
    (hb3 : base &&& 3 = 0) (hr : x.get 1#5 &&& 3 = 0) (hpre : udivrem_512_256.pre x m)
    (hw : T.toNat + 8 * 256 ≤ 2 ^ 64)
    (hTr : (x.get 10#5).toNat + 96 ≤ T.toNat ∨ T.toNat + 8 * 256 ≤ (x.get 10#5).toNat)
    (hTs : (x.get 2#5 - 272#64).toNat + 272 ≤ T.toNat ∨
      T.toNat + 8 * 256 ≤ (x.get 2#5 - 272#64).toNat)
    (hhold : HoldsData m T reciprocal_2by1_image_data) (hD : ∀ a ∈ bufWords T 256, a ∈ D)
    (hT2 : pcAt (pcAt base 986) 12 + ((hi2 ++ 0x000#12).signExtend 64 + lo2.signExtend 64) = T)
    (x' : Regs) (m' : Mem) (hF : U512Frame x m x' m') (h10 : x'.get 10#5 = x.get 10#5)
    (h11 : x'.get 11#5 = x.get 11#5) (h13 : x'.get 13#5 = x.get 12#5)
    (mm : Nat) (hmm1 : 1 ≤ mm) (hmm8 : mm ≤ 8)
    (h8 : x'.get 8#5 = BitVec.ofNat 64 mm) (hum : words m (x.get 11#5) 8 < 2 ^ (64 * mm))
    (hv3 : memWord m (x.get 12#5 + 24#64).toNat = 0#64)
    (hvt : memWord m (x.get 12#5 + 16#64).toNat ≠ 0)
    (hnum : 3 < mm + if (memWord m (x.get 12#5 + 16#64).toNat).toNat ≤
      (memWord m (x.get 11#5 + BitVec.ofNat 64 (8 * (mm - 1))).toNat).toNat then 1 else 0) :
    Reach (u512Bufs x D) P512 base (pcAt base 124) x' m' (x.get 1#5)
      (udivrem_512_256.post x m) := by
  -- `omega` and `subst_vars` do not see the address of the table.
  replace hT2 := PLift.up hT2
  have hpre0 := hpre
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn⟩, ⟨hua, hun⟩, ⟨hva, hvn⟩, hdru, hdrv, ⟨hsa, hsn⟩, hdsu, hdsv, hdsr⟩ := hpre
  rw [← regs_set_of_get' (by decide) hF.1, ← regs_set_of_get' (by decide) h8,
    ← regs_set_of_get' (by decide) h10, ← regs_set_of_get' (by decide) h11,
    ← regs_set_of_get' (by decide) h13]
  rv_exec_cut 144
  simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, BitVec.reduceSignExtend]
  rw [show pcAt base 125 + 76#64 = pcAt base 144 by simp only [pcAt]; bv_omega,
    update_aligned (pcAt_aligned hb3 144)]
  rv_exec_cut 1378
  simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, BitVec.reduceSignExtend]
  rw [show pcAt base 156 + 4096#64 + 792#64 = pcAt base 1378 by simp only [pcAt]; bv_omega,
    update_aligned (pcAt_aligned hb3 1378)]
  generalize hM1 : memStore (memStore (memStore (memStore (memStore m' _ _) _ _) _ _) _ _) _ _ = M1
  have hF1 : U512Frame x m x' M1 := by
    refine U512Frame.mem hF hpre0 ?_
    rw [← hM1]
    simp (disch := first | bv_omega | fail) only [unchangedExcept2_memStore]
    exact unchangedExcept2_refl _ _ _ _ _
  have hret1 : memWord M1 (x.get 2#5 + 18446744073709551560#64).toNat = pcAt base 127 := by
    rw [← hM1]
    simp (disch := first | bv_omega | fail) only [memWord_memStore_self, memWord_memStore_of_ne]
  refine u512_memset base x m hb3 hpre0 _ M1 ?_ ?_ ?_ 158 ?_ ?_
  all_goals try simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  intro x2 m2 hm2 hx10 hcs
  subst hm2
  have h22 : x2.get 2#5 = (x.get 2#5 + 18446744073709551424#64) := by
    rw [get_of_calleeSaved hcs (by decide)]
    simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  have hF2 : U512KFrame x m x2 (IntxRV.memFill M1 (x.get 10#5).toNat 0#8 96) (pcAt base 127) := by
    refine ⟨⟨x', hF1.memFill hpre0, ?_⟩, h22, ?_⟩
    · u512_cs' hcs
    · rw [memWord_memFill_of_disjoint _ _ _ _ _ (by bv_omega)]; exact hret1
  have h82 : x2.get 8#5 = x.get 10#5 := by
    rw [get_of_calleeSaved hcs (by decide)]
    simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  have h92 : x2.get 9#5 = BitVec.ofNat 64 mm := by
    rw [get_of_calleeSaved hcs (by decide)]
    simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  have h182 : x2.get 18#5 = x.get 11#5 := by
    rw [get_of_calleeSaved hcs (by decide)]
    simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  have h192 : x2.get 19#5 = x.get 12#5 := by
    rw [get_of_calleeSaved hcs (by decide)]
    simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  -- The words of v and u.
  have hFr := hF1.memFill hpre0
  have hw0 := hFr.memWord_v hpre0 0#64 (by decide)
  rw [BitVec.add_zero] at hw0
  have hw1 := hFr.memWord_v hpre0 8#64 (by decide)
  have hw2 := hFr.memWord_v hpre0 16#64 (by decide)
  have hu0 := hFr.memWord_u hpre0 0#64 (by decide)
  rw [BitVec.add_zero] at hu0
  have hu1 := hFr.memWord_u hpre0 8#64 (by decide)
  have hu2 := hFr.memWord_u hpre0 16#64 (by decide)
  have hu3 := hFr.memWord_u hpre0 24#64 (by decide)
  have hu4 := hFr.memWord_u hpre0 32#64 (by decide)
  have hu5 := hFr.memWord_u hpre0 40#64 (by decide)
  have hu6 := hFr.memWord_u hpre0 48#64 (by decide)
  have hu7 := hFr.memWord_u hpre0 56#64 (by decide)
  generalize hM2 : IntxRV.memFill M1 (x.get 10#5).toNat 0#8 96 = M2 at *
  rw [← regs_set_of_get' (by decide) h22, ← regs_set_of_get' (by decide) h82,
    ← regs_set_of_get' (by decide) h92, ← regs_set_of_get' (by decide) h182,
    ← regs_set_of_get' (by decide) h192]
  rv_exec_cut 268
  rv_subst
  try simp (disch := first | bv_omega | fail) only [memWord_memStore_of_ne]
  rw [hw0, hw1, hw2, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7]
  have hs := clz_ite (memWord m (x.get 12#5 + 16#64).toNat)
  rw [if_neg hvt, swarClz_expand, smear_expand] at hs
  rw [hs]
  clear hs
  simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, BitVec.reduceSignExtend]
  obtain ⟨hdn, hdn63⟩ := norm_shift _ hvt
  generalize hsd : 63 - Nat.log2 (memWord m (x.get 12#5 + 16#64).toNat).toNat = s at hdn hdn63 ⊢
  have hs64 : s < 64 := by omega
  have hsv : (BitVec.ofNat 64 s).toNat = s := by rw [BitVec.toNat_ofNat]; omega
  rw [hsv, Nat.mod_eq_of_lt hs64] at hdn
  have hvtn : (memWord m (x.get 12#5 + 16#64).toNat).toNat * 2 ^ s < 2 ^ 64 := hdn ▸ BitVec.isLt _
  generalize hM5 : memStore (memStore (memStore (memStore (memStore (memStore (memStore
      (memStore (memStore (memStore (memStore (memStore M2 _ _) _ _) _ _) _ _) _ _) _ _)
      _ _) _ _) _ _) _ _) _ _) _ _ = M5
  have hm5 : UnchangedExcept M2 M5 (x.get 2#5 + 18446744073709551424#64) 104 := by
    rw [← hM5]
    simp (disch := first | bv_omega | fail) only [unchangedExcept_memStore]
    exact unchangedExcept_refl _ _ _
  have hF5 : U512KFrame x m x2 M5 (pcAt base 127) :=
    U512KFrame.mem hF2 hpre0 fun k _ hk => hm5 k (by bv_omega)
  have hwn : words m (x.get 12#5) 3 = (memWord m (x.get 12#5).toNat).toNat + 2 ^ 64 *
      ((memWord m (x.get 12#5 + 8#64).toNat).toNat + 2 ^ 64 *
      ((memWord m (x.get 12#5 + 16#64).toNat).toNat)) := by
    simp only [words, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero,
      Nat.add_zero]
  have hsS : (BitVec.ofNat 64 s).toNat < 64 := by rw [hsv]; exact hs64
  refine u512_k3_div base x m hb3 hr hpre0 hw hTr hTs hhold hD hT2.down M1 _ M5
    (U512KFrame.callee hF5 ?_ ?_) (hM2 ▸ hm5) mm hmm1 hmm8 hum s hs64 ?_ ?_ ?_ ?_ ?_ ?_ hv3 hvt
    ?_ ?_ hvtn ?_ hnum
  all_goals try (simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]; done)
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
    exact h22.symm
  · u512_cs
  · rw [← hM5, hwn]
    simp only [words, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero,
      Nat.add_zero]
    simp (disch := first | bv_omega | fail) only [memWord_memStore_self, memWord_memStore_of_ne]
    rw [toNat_shl, funnel_shl_val _ _ _ hsS,
      funnel_shl_val _ _ _ hsS, hsv, Nat.mod_eq_of_lt hs64]
    exact norm3_val _ _ _ s hs64 hvtn
  · rw [hwn]
    calc 2 ^ 191 = 2 ^ 128 * 2 ^ 63 := by norm_num
      _ ≤ 2 ^ 128 * ((memWord m (x.get 12#5 + 16#64).toNat).toNat * 2 ^ s) :=
        Nat.mul_le_mul_left _ hdn63
      _ = (2 ^ 64 * (2 ^ 64 * ((memWord m (x.get 12#5 + 16#64).toNat).toNat))) * 2 ^ s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · -- The words of u shifted left.
    refine u512_unw m M5 (x.get 11#5) _ s hs64 ?_ ?_
    · intro i hi
      rw [← hM5]
      interval_cases i <;>
        simp only [Nat.reduceMul, Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd,
          BitVec.add_zero, ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero,
          Nat.add_zero] <;>
        simp (disch := first | bv_omega | fail) only [memWord_memStore_self,
          memWord_memStore_of_ne] <;>
        first
          | (rw [toNat_shl, hsv, Nat.mod_eq_of_lt hs64]; done)
          | (rw [funnel_shl_val _ _ _ hsS, hsv]; done)
    · rw [← hM5]
      simp only [Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]
      simp (disch := first | bv_omega | fail) only [memWord_memStore_self, memWord_memStore_of_ne]
      exact k320_un5_val _ s hs64

end IntxRV.Api

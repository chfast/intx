import IntxRV.DivNorm
import IntxRV.Gen.Api.udivrem_512_256
/-!
# The paths of `udivrem<512, 256>()`

The frame of 160 bytes with ra and s0 to s5 (`U512Frame`), the epilogue (`u512_epi`), the call of
`memset()` that zeroes the result (`u512_memset`), and the paths for u < v (`u512_ult`) and v = 0
(`u512_vzero`). See `IntxRV/Api/udivrem_512_256.lean`.
-/

namespace IntxRV.Api
open IntxRV IntxRV.Gen

section
open Lean Meta Elab Tactic

/-- Substitutes the names `w` of the run with their values `v` (`Defn w v`), from the last one.
`subst_vars` also tries every other equation of the context, which is slow in a large one. -/
elab "rv_subst" : tactic => withMainContext do
  let defs := (← getLCtx).foldl (init := #[]) fun acc d =>
    if !d.isImplementationDetail && d.type.isAppOfArity ``Defn 2 then acc.push d.fvarId else acc
  for fv in defs.reverse do
    let g ← getMainGoal
    let g' ← g.withContext do
      let d ← fv.getDecl
      let args := d.type.getAppArgs
      let g1 ← g.replaceLocalDeclDefEq fv (← mkEq args[0]! args[1]!)
      Lean.Meta.subst g1 fv
    replaceMainGoal [g']

end

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

variable {hi0 hi1 hi2 hi3 : BitVec 20} {lo0 lo1 lo2 lo3 : BitVec 12}

-- The instructions of `udivrem<512, 256>()` and its callees with the immediates of the address of
-- the table in each callee.
set_option hygiene false in
local notation "P512" => udivrem_512_256_progAt hi0 lo0 hi1 lo1 hi2 lo2 hi3 lo3

/-- The addresses of the words of `udivrem<512, 256>()`: u, v, the result, the frame of 240 bytes
with the frames of the callees and `D`. -/
abbrev u512Bufs (x : Regs) (D : List (BitVec 64)) : List (BitVec 64) :=
  bufWords (x.get 11#5) 8 ++ bufWords (x.get 12#5) 4 ++ bufWords (x.get 10#5) 12 ++
    bufWords (x.get 2#5 - 240#64) 30 ++ D

/-- The frame of `udivrem<512, 256>()` after its prologue: sp 160 bytes lower, ra and s0 to s5
saved, and the memory outside the result and the frame of 240 bytes unchanged. -/
def U512Frame (x : Regs) (m : Mem) (x' : Regs) (m' : Mem) : Prop :=
  x'.get 2#5 = x.get 2#5 + 18446744073709551456#64 ∧
  memWord m' (x.get 2#5 + 18446744073709551608#64).toNat = x.get 1#5 ∧
  memWord m' (x.get 2#5 + 18446744073709551600#64).toNat = x.get 8#5 ∧
  memWord m' (x.get 2#5 + 18446744073709551592#64).toNat = x.get 9#5 ∧
  memWord m' (x.get 2#5 + 18446744073709551584#64).toNat = x.get 18#5 ∧
  memWord m' (x.get 2#5 + 18446744073709551576#64).toNat = x.get 19#5 ∧
  memWord m' (x.get 2#5 + 18446744073709551568#64).toNat = x.get 20#5 ∧
  memWord m' (x.get 2#5 + 18446744073709551560#64).toNat = x.get 21#5 ∧
  UnchangedExcept2 m m' (x.get 10#5) 96 (x.get 2#5 - 240#64) 240 ∧
  ∀ r ∈ calleeSaved, r ∉ [2#5, 8#5, 9#5, 18#5, 19#5, 20#5, 21#5] → x'.get r = x.get r

set_option hygiene false in
/-- The callee-saved registers that the frame keeps, through the sets of the other registers. -/
macro "u512_cs" : tactic => `(tactic| (
  intro r hr' hn
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false, not_true_eq_false, not_false_eq_true] at hn ⊢))

set_option hygiene false in
/-- `u512_cs` after a call with the callee-saved registers `h`. -/
macro "u512_cs'" h:ident : tactic => `(tactic| (
  intro r hr' hn
  rw [get_of_calleeSaved $h hr']
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false, not_true_eq_false, not_false_eq_true] at hn ⊢))

/-- The end of `udivrem<512, 256>()` at 327: the restore of ra and s0 to s5 and the return, with
the result stored. -/
theorem u512_epi {D : List (BitVec 64)} (base : BitVec 64) (x : Regs) (m : Mem)
    (hr : x.get 1#5 &&& 3 = 0) (x4 : Regs) (m4 : Mem) (hF : U512Frame x m x4 m4)
    (hq : words m4 (x.get 10#5) 8 = words m (x.get 11#5) 8 / words m (x.get 12#5) 4)
    (hrem : words m4 (x.get 10#5 + 64#64) 4 = if words m (x.get 12#5) 4 = 0 then 0
      else words m (x.get 11#5) 8 % words m (x.get 12#5) 4) :
    Reach (u512Bufs x D) P512 base (pcAt base 327) x4 m4 (x.get 1#5)
      (udivrem_512_256.post x m) := by
  obtain ⟨hsp, hfra, hfs0, hfs1, hfs2, hfs3, hfs4, hfs5, hunF, hcsF⟩ := hF
  rw [← regs_set_of_get' (by decide) hsp]
  rv_exec
  rename_i wra hwra ws0 hws0 ws1 hws1 ws2 hws2 ws3 hws3 ws4 hws4 ws5 hws5
  rw [hfra] at hwra
  rw [hfs0] at hws0
  rw [hfs1] at hws1
  rw [hfs2] at hws2
  rw [hfs3] at hws3
  rw [hfs4] at hws4
  rw [hfs5] at hws5
  simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, BitVec.reduceSignExtend,
    BitVec.add_zero]
  rw [hwra.eq, update_aligned hr]
  refine Reach.refl ?_
  simp only [udivrem_512_256.post]
  simp (disch := decide) only [Regs.eq_get x]
  refine ⟨hq, hrem, hunF, ?_⟩
  intro r hr'
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte]
  all_goals first
    | (rw [Regs.eq_get x (by decide)]; bv_omega)
    | (rw [Regs.eq_get x4 (by decide), Regs.eq_get x (by decide)]
       exact hcsF _ (by decide) (by decide))
    | (rw [Regs.eq_get x (by decide)]
       first
         | exact hws0 | exact hws1 | exact hws2 | exact hws3 | exact hws4 | exact hws5)

/-- The frame after a change of the memory only in the result and below the saved registers. -/
theorem U512Frame.mem {x : Regs} {m : Mem} {x' : Regs} {m1 m2 : Mem} (hF : U512Frame x m x' m1)
    (hpre : udivrem_512_256.pre x m)
    (h : UnchangedExcept2 m1 m2 (x.get 10#5) 96 (x.get 2#5 - 240#64) 184) :
    U512Frame x m x' m2 := by
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn⟩, -, -, -, -, ⟨hsa, hsn⟩, -, -, hdsr⟩ := hpre
  obtain ⟨hsp, hfra, hfs0, hfs1, hfs2, hfs3, hfs4, hfs5, hunF, hcsF⟩ := hF
  have hw : ∀ c : BitVec 64, (x.get 2#5 - 240#64).toNat + 184 ≤ (x.get 2#5 + c).toNat →
      (x.get 2#5 + c).toNat + 8 ≤ (x.get 2#5 - 240#64).toNat + 240 →
      memWord m2 (x.get 2#5 + c).toNat = memWord m1 (x.get 2#5 + c).toNat := fun c h1 h2 =>
    memWord_of_unchangedExcept2 h _ (by omega) (by omega)
  refine ⟨hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcsF⟩
  · rw [hw 18446744073709551608#64 (by bv_omega) (by bv_omega)]; exact hfra
  · rw [hw 18446744073709551600#64 (by bv_omega) (by bv_omega)]; exact hfs0
  · rw [hw 18446744073709551592#64 (by bv_omega) (by bv_omega)]; exact hfs1
  · rw [hw 18446744073709551584#64 (by bv_omega) (by bv_omega)]; exact hfs2
  · rw [hw 18446744073709551576#64 (by bv_omega) (by bv_omega)]; exact hfs3
  · rw [hw 18446744073709551568#64 (by bv_omega) (by bv_omega)]; exact hfs4
  · rw [hw 18446744073709551560#64 (by bv_omega) (by bv_omega)]; exact hfs5
  intro k hka hkb
  rw [h k hka (by omega)]; exact hunF k hka hkb

/-- The frame after a change of the registers that keeps sp and the callee-saved registers that
the frame keeps. -/
theorem U512Frame.regs {x : Regs} {m : Mem} {x' x'' : Regs} {m' : Mem} (hF : U512Frame x m x' m')
    (h2 : x''.get 2#5 = x'.get 2#5)
    (hcs : ∀ r ∈ calleeSaved, r ∉ [2#5, 8#5, 9#5, 18#5, 19#5, 20#5, 21#5] → x''.get r = x'.get r) :
    U512Frame x m x'' m' := by
  obtain ⟨hsp, hfra, hfs0, hfs1, hfs2, hfs3, hfs4, hfs5, hunF, hcsF⟩ := hF
  exact ⟨h2.trans hsp, hfra, hfs0, hfs1, hfs2, hfs3, hfs4, hfs5, hunF,
    fun r hr hn => (hcs r hr hn).trans (hcsF r hr hn)⟩

/-- A word of u in the memory of the frame. -/
theorem U512Frame.memWord_u {x : Regs} {m : Mem} {x' : Regs} {m' : Mem} (hF : U512Frame x m x' m')
    (hpre : udivrem_512_256.pre x m) (c : BitVec 64) (hc : c.toNat + 8 ≤ 64) :
    memWord m' (x.get 11#5 + c).toNat = memWord m (x.get 11#5 + c).toNat := by
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn⟩, ⟨hua, hun⟩, -, hdru, -, ⟨hsa, hsn⟩, hdsu, -, -⟩ := hpre
  exact memWord_of_unchangedExcept2 hF.2.2.2.2.2.2.2.2.1 _ (by bv_omega) (by bv_omega)

/-- A word of v in the memory of the frame. -/
theorem U512Frame.memWord_v {x : Regs} {m : Mem} {x' : Regs} {m' : Mem} (hF : U512Frame x m x' m')
    (hpre : udivrem_512_256.pre x m) (c : BitVec 64) (hc : c.toNat + 8 ≤ 32) :
    memWord m' (x.get 12#5 + c).toNat = memWord m (x.get 12#5 + c).toNat := by
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn⟩, -, ⟨hva, hvn⟩, -, hdrv, ⟨hsa, hsn⟩, -, hdsv, -⟩ := hpre
  exact memWord_of_unchangedExcept2 hF.2.2.2.2.2.2.2.2.1 _ (by bv_omega) (by bv_omega)

/-- The call of `memset()` that zeroes the 96 bytes of the result, with the return at `r`. -/
theorem u512_memset {D : List (BitVec 64)} {Q : Regs → Mem → Prop} (base : BitVec 64) (x : Regs)
    (m : Mem) (hb3 : base &&& 3 = 0) (hpre : udivrem_512_256.pre x m) (x' : Regs) (m' : Mem)
    (h10 : x'.get 10#5 = x.get 10#5) (h11 : x'.get 11#5 = 0#64) (h12 : x'.get 12#5 = 96#64)
    (r : Nat) (h1 : x'.get 1#5 = pcAt base r)
    (hcont : ∀ x'' m'', m'' = memFill m' (x.get 10#5).toNat 0#8 96 → x''.get 10#5 = x.get 10#5 →
      (∀ i ∈ calleeSaved, x'' i = x' i) →
      Reach (u512Bufs x D) P512 base (pcAt base r) x'' m'' (x.get 1#5) Q) :
    Reach (u512Bufs x D) P512 base (pcAt base 1308) x' m' (x.get 1#5) Q := by
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn⟩, -⟩ := hpre
  refine Reach.call_sub (r := r) udivrem_512_256_progAt_memset_in
    (by rw [udivrem_512_256_progAt_length]; decide)
    (memset.reach (A := bufWords (x.get 10#5) 12) (pcAt base 1308) x' m' ?_ ?_ ?_) h1 ?_ ?_
  · rw [h1]; exact pcAt_aligned hb3 r
  · rw [h10, h12]; simp only [BitVec.toNat_ofNat]; omega
  · intro i hi
    rw [h10]
    rw [h12] at hi
    exact and_not7_mem_bufWords hra (by simpa using hi)
  · intro a ha
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr ha))
  · intro x'' m'' ⟨hm, hx10, hcs⟩
    rw [h10, h11, h12] at hm
    rw [h10] at hx10
    exact hcont x'' m'' hm hx10 hcs

/-- The path of `udivrem<512, 256>()` for u < v from 84: the quotient 0 and the remainder u. -/
theorem u512_ult {D : List (BitVec 64)} (base : BitVec 64) (x : Regs) (m : Mem)
    (hr : x.get 1#5 &&& 3 = 0) (hpre : udivrem_512_256.pre x m) (x' : Regs) (m' : Mem)
    (hF : U512Frame x m x' m') (h10 : x'.get 10#5 = x.get 10#5) (h8 : x'.get 8#5 = x.get 11#5)
    (hlt : words m (x.get 11#5) 8 < words m (x.get 12#5) 4) :
    Reach (u512Bufs x D) P512 base (pcAt base 84) x' m' (x.get 1#5)
      (udivrem_512_256.post x m) := by
  have hpre0 := hpre
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn⟩, ⟨hua, hun⟩, ⟨hva, hvn⟩, hdru, hdrv, ⟨hsa, hsn⟩, hdsu, hdsv, hdsr⟩ := hpre
  have hz : x'.get 0#5 = 0#64 := by rw [show (0#5 : BitVec 5) = 0 from rfl, Regs.get_zero]; rfl
  rw [← regs_set_of_get' (by decide) h10, ← regs_set_of_get' (by decide) h8]
  rv_exec_cut 327
  rename_i w0 hw0 w1 hw1 w2 hw2 w3 hw3
  simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte, BitVec.reduceSignExtend,
    BitVec.add_zero] at hw0 hw1 hw2 hw3 ⊢
  simp only [Defn] at hw0 hw1 hw2 hw3
  have hu0 := hF.memWord_u hpre0 0#64 (by decide)
  rw [BitVec.add_zero] at hu0
  rw [hu0] at hw0
  rw [hF.memWord_u hpre0 8#64 (by decide)] at hw1
  rw [hF.memWord_u hpre0 16#64 (by decide)] at hw2
  rw [hF.memWord_u hpre0 24#64 (by decide)] at hw3
  subst hw0 hw1 hw2 hw3
  refine u512_epi base x m hr _ _ (U512Frame.regs (U512Frame.mem hF hpre0 ?_) ?_ ?_) ?_ ?_
  · simp (disch := first | bv_omega | fail) only [unchangedExcept2_memStore]
    exact unchangedExcept2_refl _ _ _ _ _
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  · u512_cs
  · rw [Nat.div_eq_of_lt hlt]
    simp (disch := first | bv_omega | fail) only [words, BitVec.ofNat_eq_ofNat, BitVec.add_assoc,
      BitVec.reduceAdd, memWord_memStore_self, memWord_memStore_of_ne, BitVec.toNat_zero,
      Nat.mul_zero, Nat.add_zero]
  · have hV : words m (x.get 12#5) 4 ≠ 0 := by omega
    rw [if_neg hV, Nat.mod_eq_of_lt hlt]
    have hs := words_split m 4 4 (x.get 11#5)
    rw [show 4 + 4 = 8 from rfl] at hs
    rw [← lo_of_lt hs (lt_trans hlt (words_lt m 4 _))]
    simp (disch := first | bv_omega | fail) only [words, BitVec.ofNat_eq_ofNat, BitVec.add_assoc,
      BitVec.reduceAdd, memWord_memStore_self, memWord_memStore_of_ne, Nat.mul_zero, Nat.add_zero]

/-- The frame after a call, which keeps the callee-saved registers. -/
theorem U512Frame.callee {x : Regs} {m : Mem} {x' x3 : Regs} {m' : Mem} (hF : U512Frame x m x' m')
    (hcs : ∀ i ∈ calleeSaved, x3 i = x' i) : U512Frame x m x3 m' := by
  have h0 : ∀ i ∈ calleeSaved, i ≠ 0 := by decide
  refine U512Frame.regs hF ?_ fun r hr _ => ?_
  · rw [← Regs.eq_get x3 (by decide), hcs _ (by decide), Regs.eq_get x' (by decide)]
  · rw [← Regs.eq_get x3 (h0 r hr), hcs r hr, Regs.eq_get x' (h0 r hr)]

/-- The frame after `memset()` of the result. -/
theorem U512Frame.memFill {x : Regs} {m : Mem} {x' : Regs} {m' : Mem} (hF : U512Frame x m x' m')
    (hpre : udivrem_512_256.pre x m) :
    U512Frame x m x' (IntxRV.memFill m' (x.get 10#5).toNat 0#8 96) :=
  U512Frame.mem hF hpre (unchangedExcept2_of _ _ (unchangedExcept_memFill m' (x.get 10#5) 0#8 96))

/-- A word of the result after `memset()`. -/
theorem u512_memFill_zero {x : Regs} {m : Mem} (m' : Mem) (hpre : udivrem_512_256.pre x m)
    (c : BitVec 64) (hc : c.toNat + 8 ≤ 96) :
    memWord (IntxRV.memFill m' (x.get 10#5).toNat 0#8 96) (x.get 10#5 + c).toNat = 0#64 := by
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn⟩, -⟩ := hpre
  exact memWord_memFill_zero _ _ _ _ (by bv_omega)

/-- The path of `udivrem<512, 256>()` for v = 0 from 336: `memset()` of the result. -/
theorem u512_vzero {D : List (BitVec 64)} (base : BitVec 64) (x : Regs) (m : Mem)
    (hb3 : base &&& 3 = 0) (hr : x.get 1#5 &&& 3 = 0) (hpre : udivrem_512_256.pre x m)
    (x' : Regs) (m' : Mem) (hF : U512Frame x m x' m') (h10 : x'.get 10#5 = x.get 10#5)
    (hv : words m (x.get 12#5) 4 = 0) :
    Reach (u512Bufs x D) P512 base (pcAt base 336) x' m' (x.get 1#5)
      (udivrem_512_256.post x m) := by
  rw [← regs_set_of_get' (by decide) h10]
  rv_exec_cut 1308
  simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  rw [show pcAt base 338 + 4096#64 + BitVec.signExtend 64 3880#12 = pcAt base 1308 by
      simp only [pcAt, BitVec.reduceSignExtend]; bv_omega,
    update_aligned (pcAt_aligned hb3 1308)]
  have hF1 : U512Frame x m ((((((x'.set (10#5) (x.get 10#5)).set 12#5 96#64).set 11#5 0#64).set
      (1#5) (pcAt base 338 + 4096#64)).set (1#5) (pcAt base 340))) m' :=
    U512Frame.regs hF (by simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte])
      (by u512_cs)
  refine u512_memset base x m hb3 hpre _ m' ?_ ?_ ?_ 340 ?_ ?_
  all_goals try simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  intro x'' m'' hm hx10 hcs
  subst hm
  have hF2 := (hF1.memFill hpre).callee hcs
  rv_exec_cut 327
  have hz : ∀ c : BitVec 64, c.toNat + 8 ≤ 96 →
      memWord (IntxRV.memFill m' (x.get 10#5).toNat 0#8 96) (x.get 10#5 + c).toNat = 0#64 :=
    u512_memFill_zero m' hpre
  have hz0 := hz 0#64 (by decide)
  rw [BitVec.add_zero] at hz0
  refine u512_epi base x m hr _ _ (U512Frame.regs hF2 ?_ ?_) ?_ ?_
  · simp (config := { decide := true }) only [Regs.get_set, ↓reduceIte]
  · u512_cs
  · rw [hv, Nat.div_zero]
    simp (disch := decide) only [words, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
      hz, hz0, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero]
  · rw [if_pos hv]
    simp (disch := decide) only [words, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
      hz, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero]

/-- The words of the result after `memset()`. -/
theorem u512_memFill_words {x : Regs} {m : Mem} (m' : Mem) (hpre : udivrem_512_256.pre x m) :
    ∀ (j k : Nat), 8 * (k + j) ≤ 96 →
      words (IntxRV.memFill m' (x.get 10#5).toNat 0#8 96) (x.get 10#5 + BitVec.ofNat 64 (8 * k)) j
        = 0
  | 0, _, _ => rfl
  | j + 1, k, h => by
    rw [words, u512_memFill_zero m' hpre _ (by rw [BitVec.toNat_ofNat]; omega),
      show x.get 10#5 + BitVec.ofNat 64 (8 * k) + 8 = x.get 10#5 + BitVec.ofNat 64 (8 * (k + 1)) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega,
      u512_memFill_words m' hpre j (k + 1) (by omega)]
    rfl

/-- The `U` words of u that hold its `mm` significant words. -/
theorem u512_words_u (m : Mem) (u : BitVec 64) (mm U : Nat) (hU : mm ≤ U) (hU8 : U ≤ 8)
    (hum : words m u 8 < 2 ^ (64 * mm)) : words m u U = words m u 8 := by
  have hs := words_split m U (8 - U) u
  rw [show U + (8 - U) = 8 by omega] at hs
  exact lo_of_lt hs (lt_of_lt_of_le hum (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- The words of u in the memory of the frame. -/
theorem U512Frame.words_u {x : Regs} {m : Mem} {x' : Regs} {m' : Mem} (hF : U512Frame x m x' m')
    (hpre : udivrem_512_256.pre x m) (k : Nat) (hk : k ≤ 8) :
    words m' (x.get 11#5) k = words m (x.get 11#5) k := by
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre
  simp (disch := decide) only [Regs.eq_get x] at hpre
  obtain ⟨⟨hra, hrn⟩, ⟨hua, hun⟩, -, hdru, -, ⟨hsa, hsn⟩, hdsu, -, -⟩ := hpre
  exact words_of_unchangedExcept2 hF.2.2.2.2.2.2.2.2.1 k _ (by omega) (by omega) (by omega)

/-- The table of the reciprocal in the memory of the frame. -/
theorem U512Frame.holdsData {x : Regs} {m : Mem} {x' : Regs} {m' : Mem} {T : BitVec 64}
    (hF : U512Frame x m x' m') (hw : T.toNat + 8 * 256 ≤ 2 ^ 64)
    (hTr : (x.get 10#5).toNat + 96 ≤ T.toNat ∨ T.toNat + 8 * 256 ≤ (x.get 10#5).toNat)
    (hTs : (x.get 2#5 - 240#64).toNat + 240 ≤ T.toNat ∨
      T.toNat + 8 * 256 ≤ (x.get 2#5 - 240#64).toNat)
    (hhold : HoldsData m T reciprocal_2by1_image_data) :
    HoldsData m' T reciprocal_2by1_image_data :=
  holdsData_of_unchangedExcept2 hF.2.2.2.2.2.2.2.2.1 _ T hw hTr hTs hhold

/-- The words of the result from the word `k` after `memset()` and a callee that writes its first
`U ≤ k` words and the `lb` bytes at `b` outside the result. -/
theorem u512_res_zero {x : Regs} {m : Mem} (m' m4 : Mem) (hpre : udivrem_512_256.pre x m)
    (U : Nat) {b : BitVec 64} {lb : Nat}
    (hunc : UnchangedExcept2 (IntxRV.memFill m' (x.get 10#5).toNat 0#8 96) m4 (x.get 10#5)
      (8 * U) b lb)
    (hb : (x.get 10#5).toNat + 96 ≤ b.toNat ∨ b.toNat + lb ≤ (x.get 10#5).toNat)
    (k j : Nat) (hk : U ≤ k) (hkj : k + j ≤ 12) :
    words m4 (x.get 10#5 + BitVec.ofNat 64 (8 * k)) j = 0 := by
  have hpre' := hpre
  simp only [udivrem_512_256.pre, Buf, Disjoint] at hpre'
  simp (disch := decide) only [Regs.eq_get x] at hpre'
  obtain ⟨⟨hra, hrn⟩, -⟩ := hpre'
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  have ha : (x.get 10#5 + BitVec.ofNat 64 (8 * k)).toNat = (x.get 10#5).toNat + 8 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [words_of_unchangedExcept2 hunc j _ (by omega) (by omega) (by omega)]
  exact u512_memFill_words m' hpre j k (by omega)

/-- The 8 words of the quotient after `memset()` and a callee that writes its first `U` words and
the `lb` bytes at `b` outside the result. -/
theorem u512_quot_words {x : Regs} {m : Mem} (m' m4 : Mem) (hpre : udivrem_512_256.pre x m)
    (U : Nat) (hU8 : U ≤ 8) {b : BitVec 64} {lb : Nat}
    (hunc : UnchangedExcept2 (IntxRV.memFill m' (x.get 10#5).toNat 0#8 96) m4 (x.get 10#5)
      (8 * U) b lb)
    (hb : (x.get 10#5).toNat + 96 ≤ b.toNat ∨ b.toNat + lb ≤ (x.get 10#5).toNat) :
    words m4 (x.get 10#5) 8 = words m4 (x.get 10#5) U := by
  have hs := words_split m4 U (8 - U) (x.get 10#5)
  rw [show U + (8 - U) = 8 by omega,
    u512_res_zero m' m4 hpre U hunc hb U (8 - U) le_rfl (by omega), Nat.mul_zero,
    Nat.add_zero] at hs
  exact hs

end IntxRV.Api

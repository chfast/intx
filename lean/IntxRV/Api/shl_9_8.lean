import IntxRV.Gen.Api.shl_9_8
import IntxRV.Arith
import IntxRV.ApiModel
import IntxRV.Shift
/-!
# `shl()` of 8 words into 9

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

`shl_9_8.spec` states it for the RV64 machine code of `shl_9_8` in `IntxRV/Api.cpp` (generated in
`IntxRV/Gen/Api/`, see `IntxRV/README.md`). The function stores the funnel shifts of the words
(`sll`, `srl`) without a branch for the shift 0. `rv_exec` runs it, and `val_shl_words` gives the
value from the words, through the model `Intx.Model.shl` and
its proof `shl_spec`.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
-- The paths use different lemmas of the same simp calls.
set_option linter.unusedSimpArgs false

namespace IntxRV.Api
open IntxRV IntxRV.Gen

/-- The run from the start of the code to the return address in ra. -/
theorem shl_9_8.reach (base : BitVec 64) (x : Regs) (m : Mem) (hra : x.get 1#5 &&& 3 = 0)
    (hpre : shl_9_8.pre x m) :
    Reach (shl_9_8.bufs x) shl_9_8_prog base (pcAt base 0) x m (x.get 1#5) (shl_9_8.post x m) := by
  simp only [shl_9_8.pre, shl_9_8.bufs, Buf, Disjoint] at hpre ⊢
  simp (disch := decide) only [Regs.eq_get x] at hpre ⊢
  obtain ⟨hbr, hbx, habi, hdis, hsh⟩ := hpre
  have hs : (x.get 12#5).toNat < 64 := by
    have := toNat_of_signExtend habi (by omega); omega
  rw [← toNat_of_signExtend habi (by omega)] at hsh
  rv_exec
  all_goals try rv_val
  all_goals simp only [update_aligned hra]
  all_goals refine Reach.refl ?_
  all_goals simp only [shl_9_8.post, calleeSaved, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  all_goals simp (disch := decide) only [Regs.eq_get x]
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals try (simp (disch := first | bv_omega | fail) only [unchangedExcept_memStore,
    unchangedExcept_refl]; done)
  all_goals try (simp (config := { decide := true }) only [Regs.set_apply, ↓reduceIte,
    BitVec.ofNat_eq_ofNat, and_self, and_true, true_and] <;>
    simp (disch := decide) only [Regs.eq_get x, and_self] <;> done)
  all_goals
    rw [← toNat_of_signExtend habi (by omega), ← val_wordList, ← val_wordList]
    apply val_shl_words _ _ (length_wordList ..) (length_wordList ..) _ hs
    intro i hi
  all_goals simp only [Defn] at *
  all_goals subst_vars
  all_goals interval_cases i
  all_goals simp (config := { decide := true }) (disch := first | bv_omega | fail) only [wordList,
    List.getElem_cons_zero, List.getElem_cons_succ, UInt64.toNat_ofBitVec, BitVec.ofNat_eq_ofNat,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, memWord_memStore_self,
    memWord_memStore_of_ne, ↓reduceIte, Nat.reduceSub, Nat.reduceAdd, BitVec.reduceSetWidth,
    subw_64_toNat _ hs, Nat.mod_eq_of_lt hs, dite_true, dite_false, Nat.lt_irrefl]
  all_goals first
    | (rw [shl_top_val _ _ hs, Nat.zero_mul, Nat.zero_mod, Nat.zero_add]; done)
    | (rw [toNat_xor_allOnes_mod_64, Nat.mod_eq_of_lt hs, ushiftRight_one_ushiftRight _ _ hs,
        toNat_shl_or_shr _ _ _ hs]; done)
    | (simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.zero_div, Nat.add_zero]; done)

theorem shl_9_8.proof_of_decodes (hdec : shl_9_8.decodes) : shl_9_8.spec :=
  runsM_of_reach hdec fun base ret _ hr _ x m hx1 hpre => by
    have hx : x.get 1#5 = ret := by rw [← Regs.eq_get x (by decide)]; exact hx1
    have h := shl_9_8.reach base x m (hx ▸ hr) hpre
    rwa [pcAt_zero, hx] at h

end IntxRV.Api

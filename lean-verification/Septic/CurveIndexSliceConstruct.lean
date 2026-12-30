import Septic.CurveIndexSliceModel
import Septic.NinetyLabels

/-! Записка 04. §4. Построение поля меток на прямой u = 1. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}

theorem slice_factor (hj : j < 7) (hi : Function.Injective z)
    (hz : ∀ i, sliceValue j (z i) = s) :
    sevenPolynomial z = slicePoly j s := by
  apply sub_eq_zero.mp
  apply vanishes_at_seven hi
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_sub]
    by_cases h : n = 7
    · subst n
      have hh := (slice_monic hj s).coeff_natDegree
      rw [slice_degree hj] at hh
      rw [seven_leading,hh,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [seven_degree]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [slice_degree hj]; omega),sub_zero]
  intro i
  have he : aeval (z i) (slicePoly j s) = 0 := (slice_root.mpr (hz i))
  rw [map_sub,he,sub_zero,sevenPolynomial,pointsPolynomial,map_prod]
  exact prod_eq_zero (mem_univ i) (by rw [map_sub,aeval_X,aeval_C]; simp)

variable [CharZero M] [IsAlgClosed M]

theorem construct_slice (hj : j = 1 ∨ j = 2) (ht : Transcendental k s) :
    ∃ (L : IntermediateField k M) (t : L) (u : Label → L), (t : M) = s ∧ SliceModel k j t u := by
  have hl : j < 7 := by omega
  let p := slicePoly j s
  have hc : Fintype.card (p.rootSet M) = 7 :=
    (card_rootSet_eq_natDegree (slice_separable hj ht) (IsAlgClosed.splits_codomain _)).trans
      (slice_degree hl _)
  let e := (Fintype.equivFinOfCardEq hc).symm
  let z : Label → M := fun i => (e i).val
  have hi : Function.Injective z := Subtype.val_injective.comp e.injective
  have hz (i : Label) : sliceValue j (z i) = s :=
    slice_root.mp ((mem_rootSet_of_ne (show p ≠ 0 from (slice_monic hl _).ne_zero)).mp
      (e i).property)
  let L := labelField k z
  let u := labelIn k z
  let t := sliceValue j (u 0)
  have he : L.val t = s := by
    unfold t sliceValue
    rw [map_add,map_pow,map_pow]
    exact hz 0
  have hu : Function.Injective u := fun _ _ he => hi (congrArg L.val he)
  have hr (i : Label) : sliceValue j (u i) = t := by
    apply L.val.injective
    change L.val (sliceValue j (u i)) = L.val t
    rw [he,sliceValue,map_add,map_pow,map_pow]
    exact hz i
  exact ⟨L,t,u,he,hj,fun ha => ht (he ▸ ha.algHom L.val),
    slice_factor hl hu hr,labelIn_generate k z⟩

end Septic.CurveIndex

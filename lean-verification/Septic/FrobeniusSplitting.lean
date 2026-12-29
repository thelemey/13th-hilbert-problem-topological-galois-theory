import Septic.NinetyDiscriminant

/-! Записка 54. §3. Поле разложения и сепарабельность по семи различным корням в заданном надполе. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety IntermediateField Module
open scoped Classical IntermediateField
variable {K R : Type} [Field K] [Field R] [Algebra K R] {z : Label → R} {s : K}

variable (hp : sevenPolynomial z = poly 14 (algebraMap K R s))
include hp

theorem poly_map : (poly 14 s).map (algebraMap K R) = sevenPolynomial z := by
  rw [map_poly,map_ofNat,hp]

theorem roots_set : (poly 14 s).rootSet R = Set.range z := by
  ext x
  rw [mem_rootSet_of_ne (show poly 14 s ≠ 0 from (poly_monic _ _).ne_zero),
    ← eval_map_algebraMap,poly_map hp]
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,
    prod_eq_zero_iff,mem_univ,true_and,sub_eq_zero,Set.mem_range]
  exact exists_congr fun _ => eq_comm

theorem splits_inside : IsSplittingField K (labelField K z) (poly 14 s) := by
  have hh : (poly 14 s).Splits (algebraMap K R) := by
    apply (splits_id_iff_splits _).mp
    rw [poly_map hp,sevenPolynomial,pointsPolynomial]
    exact splits_prod _ fun i _ => splits_X_sub_C _
  unfold labelField
  rw [← roots_set hp]
  exact adjoin_rootSet_isSplittingField hh

theorem inside_equation :
    sevenPolynomial (labelIn K z) = poly 14 (algebraMap K (labelField K z) s) := by
  let j := (labelField K z).val
  apply Polynomial.map_injective j.toRingHom j.injective
  rw [map_poly,map_ofNat]
  have he : j.toRingHom (algebraMap K (labelField K z) s) = algebraMap K R s :=
    j.commutes s
  rw [he,← hp]
  simp only [sevenPolynomial,pointsPolynomial,Polynomial.map_prod,Polynomial.map_sub,
    map_X,map_C]
  rfl

theorem inside_galois (hi : Function.Injective z) :
    FiniteDimensional K (labelField K z) ∧ IsGalois K (labelField K z) := by
  letI := splits_inside hp
  have hs : (poly 14 s).Separable := by
    apply (separable_map (algebraMap K R)).mp
    rw [poly_map hp,sevenPolynomial,pointsPolynomial]
    exact separable_prod_X_sub_C_iff.mpr hi
  exact ⟨IsSplittingField.finiteDimensional _ (poly 14 s),
    IsGalois.of_separable_splitting_field hs⟩

end Septic.Frobenius

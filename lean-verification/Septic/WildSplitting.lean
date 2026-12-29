import Septic.WildPolynomial

/-! Записка 56. §3. Поле одного корня, сдвиги и верхняя граница степени. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField
open scoped Classical IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {b : K} {z : L}
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

variable (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤)
include hz

section
variable [CharP L 17]

theorem root_shifts (x : L) : x^17-x = algebraMap K L b ↔ ∃ i, z+prime L i = x := by
  rw [← hz,← sub_eq_zero]
  have he : x^17-x-(z^17-z) = (stepPoly (z^17-z)).eval x := by simp [stepPoly]
  rw [he,step_product]
  simp only [eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff,mem_univ,true_and,sub_eq_zero]
  exact exists_congr fun _ => eq_comm

theorem deck_translation (g : L ≃ₐ[K] L) : ∃ i, z + prime L i = g z := by
  apply (root_shifts hz _).mp
  rw [← map_pow,← map_sub,hz,g.commutes]

include hg in
theorem step_splitting : IsSplittingField K L (stepPoly b) := by
  rw [isSplittingField_iff_intermediateField]
  constructor
  · apply (splits_id_iff_splits _).mp
    rw [step_map,← hz,step_product]
    exact splits_prod _ fun i _ => splits_X_sub_C _
  apply eq_top_iff.mpr
  rw [← hg]
  apply adjoin_le_iff.mpr
  apply Set.singleton_subset_iff.mpr
  apply subset_adjoin
  rw [mem_rootSet_of_ne (step_monic b).ne_zero,step_eval]
  exact hz

include hg in
theorem step_galois : FiniteDimensional K L ∧ IsGalois K L := by
  letI := (algebraMap K L).charP (algebraMap K L).injective 17
  letI := step_splitting hz hg
  exact ⟨IsSplittingField.finiteDimensional L (stepPoly b),
    IsGalois.of_separable_splitting_field (step_separable b)⟩
end

include hg

theorem step_rank : finrank K L = (minpoly K z).natDegree := by
  rw [← adjoin.finrank (step_integral hz),hg,IntermediateField.finrank_top']

theorem step_bound : finrank K L ≤ 17 := by
  rw [step_rank hz hg,← step_degree b]
  exact natDegree_le_of_dvd (minpoly.dvd K z ((step_eval _ _).mpr hz)) (step_monic _).ne_zero

theorem step_minpoly (hr : finrank K L = 17) : minpoly K z = stepPoly b := by
  symm
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (step_integral hz)) (step_monic _)
    (minpoly.dvd K z ((step_eval _ _).mpr hz)) (by rw [step_degree,← step_rank hz hg,hr])

end Septic.Wild

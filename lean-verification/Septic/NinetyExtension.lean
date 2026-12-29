import Septic.NinetyGroup
import Septic.TwoExternal
import Septic.JumpDegree

/-! Записка 52. Поле, порождённое семёркой, есть галуасово расширение степени 2520. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}

theorem generated (hg : adjoin k (Set.range z) = ⊤) :
    adjoin k⟮s⟯ (Set.range z) = ⊤ := by
  apply top_unique
  intro x _
  change x ∈ (adjoin k⟮s⟯ (Set.range z)).restrictScalars k
  rw [restrictScalars_adjoin_eq_sup,hg,sup_eq_right.mpr le_top]
  trivial

theorem splitting (hp : sevenPolynomial z = poly (algebraMap k M l) s)
    (hg : adjoin k (Set.range z) = ⊤) : IsSplittingField k⟮s⟯ M (over l s) := by
  have he : (over l s).map (algebraMap k⟮s⟯ M) = sevenPolynomial z := by
    rw [over,map_poly,hp]
    rfl
  have hr : (over l s).rootSet M = Set.range z := by
    ext x
    rw [mem_rootSet_of_ne (show over l s ≠ 0 from (poly_monic _ _).ne_zero),
      ← eval_map_algebraMap,he,hp,eval_poly,sub_eq_zero]
    exact (labels_iff hp x).symm
  rw [isSplittingField_iff_intermediateField,hr]
  refine ⟨?_,generated hg⟩
  apply (splits_id_iff_splits _).mp
  rw [he,sevenPolynomial,pointsPolynomial]
  exact splits_prod _ fun i _ => splits_X_sub_C _

theorem extension [CharZero k] [CharZero M] [IsAlgClosed k]
    (hl : Parameter l) (hs : Transcendental k s) (hi : Function.Injective z)
    (hp : sevenPolynomial z = poly (algebraMap k M l) s) (hg : adjoin k (Set.range z) = ⊤) :
    CurveField k M ∧ IsGalois k⟮s⟯ M ∧ finrank k⟮s⟯ M = 2520 ∧
      ∃ ρ : A7 ≃* (M ≃ₐ[k⟮s⟯] M), ∀ g i, ρ g (z i) = z (g • i) := by
  letI := splitting hp hg
  letI := IsSplittingField.finiteDimensional M (over l s)
  letI : Normal k⟮s⟯ M := Normal.of_isSplittingField (over l s)
  letI : IsGalois k⟮s⟯ M := ⟨⟩
  have h : CurveField k M := by
    constructor
    · rw [← hg]
      exact fg_adjoin_of_finite (Set.finite_range _)
    · rw [trdeg_step_external hs,trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic k⟮s⟯ M),add_zero]
  obtain ⟨ρ,hρ⟩ := galois hl h hs hp hi (generated hg)
  exact ⟨h,inferInstance,degree_A7 ρ,ρ,hρ⟩

end Septic.Ninety

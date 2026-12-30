import Septic.GeometricAction
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Записка 04. §7, лемма 4. Обмен двух совместно независимых наборов коэффициентов. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open IntermediateField MvPolynomial
open scoped Classical IntermediateField
variable {k M E J : Type} [Field k] [Field M] [Field E] [Algebra k M] [Algebra k E]
    [Algebra E M] [IsScalarTower k E M] [IsAlgClosed M]

omit [Algebra k E] [Algebra E M] [IsScalarTower k E M] in
theorem independent_permute {a : J → M} (ha : AlgebraicIndependent k a) (e : Equiv.Perm J) :
    ∃ σ : M ≃ₐ[k] M, ∀ i, σ (a i) = a (e i) := by
  let D := adjoin k (Set.range a)
  have he : adjoin k (Set.range (a ∘ e)) = D := by
    rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
  have hb := ha.comp e e.injective
  let f : D ≃ₐ[k] D := (ha.aevalEquivField.symm.trans hb.aevalEquivField).trans (equivOfEq he)
  obtain ⟨σ,hσ⟩ := ambient_extension D.val f
  refine ⟨σ,fun i => ?_⟩
  let p := X (R:=k) i
  let w := algebraMap (MvPolynomial J k) (FractionRing (MvPolynomial J k)) p
  have hh : D.val (ha.aevalEquivField w) = a i :=
    (ha.aevalEquivField_algebraMap_apply_coe p).trans (aeval_X _ _)
  have ht := hσ (ha.aevalEquivField w)
  rw [hh] at ht
  refine ht.trans ?_
  change (hb.aevalEquivField (ha.aevalEquivField.symm (ha.aevalEquivField w))).val = _
  rw [AlgEquiv.symm_apply_apply]
  exact (hb.aevalEquivField_algebraMap_apply_coe p).trans (aeval_X _ _)

theorem independent_replace {a : J → E} {b : J → M}
    (ha : AlgebraicIndependent k a) (hb : AlgebraicIndependent E b) :
    ∃ σ : M ≃ₐ[k] M, ∀ i, σ (algebraMap E M (a i)) = b i := by
  obtain ⟨σ,hσ⟩ := independent_permute (ha.sumElim_comp hb) (Equiv.sumComm J J)
  exact ⟨σ,fun i => hσ (.inr i)⟩

end Septic.CurveIndex

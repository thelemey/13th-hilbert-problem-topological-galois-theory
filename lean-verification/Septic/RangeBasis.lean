import Septic.FreePlanes
import Septic.HamiltonPoints
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Записка 47. Смена поля коэффициентов на его образ в надполе
и перенос размеченных корней. -/
namespace Septic
open IntermediateField
variable {k F M : Type} [Field k] [Field F] [Field M] [Algebra k F] [Algebra k M] [Algebra F M]
    [IsScalarTower k F M] {a b c u : F} {x : Label → F} {T : Label → M}
open Polynomial Finset

omit [Algebra k M] [Algebra k F] [IsScalarTower k F M] [Algebra F M] in
theorem RootLabels.map (hx : RootLabels a b c x) (φ : F →+* M) :
    RootLabels (φ a) (φ b) (φ c) (φ ∘ x) := by
  refine ⟨φ.injective.comp hx.inj,?_,?_⟩
  · intro i
    simpa [f] using congrArg φ (hx.roots i)
  · intro y hy
    have hh := congrArg (Polynomial.map φ) (septic_product hx)
    have he : (∏ i, (X - C (φ (x i)))) = septic (φ a) (φ b) (φ c) := by
      simpa [sevenPolynomial,pointsPolynomial,septic,Polynomial.map_prod] using hh
    rw [← eval_septic,← he,map_prod] at hy
    obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hy
    exact ⟨i,(sub_eq_zero.mp (show y - φ (x i) = 0 by simpa using hi)).symm⟩

theorem range_basis (k : Type) [Field k] [Algebra k F] [Algebra k M] [IsScalarTower k F M]
    (ht : IsTranscendenceBasis F T) :
    ∃ E : IntermediateField k M, Algebra.trdeg k E = Algebra.trdeg k F ∧
      (∀ y : F, algebraMap F M y ∈ E) ∧ IsTranscendenceBasis E T := by
  let j := IsScalarTower.toAlgHom k F M
  let E := j.fieldRange
  let e : F ≃ₐ[k] E := AlgEquiv.ofInjectiveField j
  letI : Algebra F E := e.toAlgHom.toAlgebra
  letI : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.IsAlgebraic F E := ⟨fun a => by
    obtain ⟨y,rfl⟩ := e.surjective a
    exact isAlgebraic_algebraMap (A := E) y⟩
  refine ⟨E,e.trdeg_eq.symm,fun y => ⟨y,rfl⟩,?_⟩
  apply (ht.1.extendScalars E).isTranscendenceBasis_of_trdeg_le_of_finite
  rw [ht.cardinalMk_eq_trdeg,← trdeg_add_eq F E]
  exact le_add_self

end Septic

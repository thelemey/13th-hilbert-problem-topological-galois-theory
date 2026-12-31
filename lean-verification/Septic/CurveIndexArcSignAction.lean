import Septic.CurveIndexOrbitWeights
import Mathlib.RingTheory.Localization.FractionRing

/-! Записка 04. §2, лемма 3. Одновременная смена знаков двух независимых параметров. -/
namespace Septic.CurveIndex
open MvPolynomial
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]

noncomputable def signVariables (k I : Type) [Field k] :
    MvPolynomial I k ≃ₐ[k] MvPolynomial I k := by
  let f : MvPolynomial I k →ₐ[k] MvPolynomial I k := aeval (fun i => -X i)
  have he : f.comp f = AlgHom.id k _ := by
    ext i
    simp [f]
  exact AlgEquiv.ofAlgHom f f he he

theorem signVariables_X (k : Type) [Field k] {I : Type} (i : I) :
    signVariables k I (X i) = -X i := aeval_X _ _

theorem sign_pair (k : Type) [Field k] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (u v : F) (β : F ≃ₐ[k] F),
      AlgebraicIndependent k (twoCoeffs u v) ∧ β u = -u ∧ β v = -v := by
  let I := Unit ⊕ Unit
  let R := MvPolynomial I k
  let F := FractionRing R
  let i := IsScalarTower.toAlgHom k R F
  let β : F ≃ₐ[k] F := IsFractionRing.algEquivOfAlgEquiv (signVariables k I)
  have hh (j : I) : β (i (X j)) = -i (X j) := by
    change IsFractionRing.algEquivOfAlgEquiv (signVariables k I)
      (algebraMap R F (X j)) = -algebraMap R F (X j)
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap,signVariables_X,map_neg]
  refine ⟨F,inferInstance,inferInstance,i (X (.inl ())),i (X (.inr ())),β,?_,hh _,hh _⟩
  have he : twoCoeffs (i (X (.inl ()))) (i (X (.inr ()))) = i ∘ X := by
    funext j
    cases j <;> rfl
  rw [he]
  exact (algebraicIndependent_X I k).map' (f:=i) (IsFractionRing.injective R F)

end Septic.CurveIndex

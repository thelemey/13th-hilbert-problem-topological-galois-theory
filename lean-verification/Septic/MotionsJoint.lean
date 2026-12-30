import Septic.MotionsRatio
import Septic.AmbientFixed

/-! Записка 61. §4. Восстановление переменной над исходным полем коэффициентов по двум функциям с единственными противоположными полюсами. -/
namespace Septic.Motions
open Polynomial 
open scoped Classical
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] {V : ValuationSubring Ω}
    {x y : Ω} {P Q : M[X]}

open IntermediateField
open scoped IntermediateField

theorem pole_joint [CharZero Ω] [IsAlgClosed Ω] (ht : Transcendental M x)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree)
    {d : ℕ} (h₁ : P.coeff d ≠ 0) (h₂ : P.coeff (d+1) ≠ 0) :
    x ∈ M⟮aeval x P,aeval x⁻¹ Q⟯ := by
  let D := M⟮aeval x P,aeval x⁻¹ Q⟯
  have hx : x ≠ 0 := fun he => ht (he.symm ▸ isAlgebraic_zero)
  apply Descent.fixed_over
  intro σ
  have he : aeval x P = aeval (σ x) P := by
    refine (σ.commutes (⟨_,mem_adjoin_pair_left M _ _⟩ : D)).symm.trans ?_
    exact (aeval_algHom_apply (σ.restrictScalars M) x P).symm
  have hf : aeval x⁻¹ Q = aeval (σ x)⁻¹ Q := by
    rw [← map_inv₀]
    refine (σ.commutes (⟨_,mem_adjoin_pair_right M _ _⟩ : D)).symm.trans ?_
    exact (aeval_algHom_apply (σ.restrictScalars M) x⁻¹ Q).symm
  exact opposite_polynomials ht hx ((_root_.map_ne_zero _).mpr hx) hp hq he hf h₁ h₂

end Septic.Motions

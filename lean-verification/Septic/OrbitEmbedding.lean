import Septic.RadicalStage

/-! Записка 43, §6. Перенос сопряжённых через общее поле Ω.
Коэффициенты интерполяции переносятся отдельно от координат. -/
namespace Septic
open Polynomial IntermediateField

variable {E M F N Ω : Type} [Field E] [Field M] [Field F] [Field N] [Field Ω]
    [Algebra E M] [Algebra F N] [Algebra E Ω] [Algebra F Ω]
    [IsGalois E M]

theorem orbit_embedding (π : A7 ≃* (M ≃ₐ[E] M)) (τ : A7 ≃* (N ≃ₐ[F] N))
    {x y : Label → M} {w : Label → N} (hπ : PermutesSeven π x) (hτ : PermutesSeven τ w)
    (hy : PermutesSeven π y) (hi : Function.Injective x) (hj : Function.Injective y)
    (f : E →+* F) (hf : (algebraMap F Ω).comp f = algebraMap E Ω)
    (j : M →ₐ[E] Ω) (l : N →ₐ[F] Ω) (hw : ∀ i, l (w i) = j (x i)) :
    ∃ z : Label → N, PermutesSeven τ z ∧ Function.Injective z ∧ ∀ i, l (z i) = j (y i) := by
  obtain ⟨P,hP⟩ := orbit_polynomial π hπ hy hi hj
  let z (i : Label) := aeval (w i) (P.map f)
  have he (i : Label) : l (z i) = j (y i) := by
    unfold z
    rw [← hP i,← aeval_algHom_apply,← aeval_algHom_apply,hw,aeval_def,eval₂_map,hf,aeval_def]
  refine ⟨z,?_,?_,he⟩
  · intro g i
    unfold z
    rw [← aeval_algHom_apply,hτ]
  · intro u v huv
    exact hj (j.injective ((he u).symm.trans ((congrArg l huv).trans (he v))))

end Septic

import Septic.QuarticMotionMarkedJacobian
import Septic.QuarticMotionTaylorDifferential

/-! Записка 62. §9. Координатная карта ранга три даёт обратную подстановку первого порядка. -/
namespace Septic.QuarticMotion
open Finset Motions MvPowerSeries
open scoped Classical
variable {M : Type} [Field M] [Algebra ℂ M] [CharZero M]
    {a b z : M} {x : Label → M} {e : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ}
    {α : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] boundedAlgebra}

structure ImmersedAt (e : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ)
    (α : Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] boundedAlgebra) : Prop where
  chart : ∃ (f : (Fin 3 → ℂ) → Label → ℂ) (D : (Fin 3 → ℂ) →L[ℂ] (Label → ℂ)),
    (∀ u ∈ unitPoly, ContinuousAt f u) ∧ f 0 = e ∘ affineLabel ℂ x ∧
    HasFDerivAt f D 0 ∧ Function.Injective D ∧
    ∀ w i, atPoint w (α (affineLabel ℂ x i)) = f w.val i

omit [CharZero M] in
theorem ImmersedAt.center (h : ImmersedAt e α) (w : punctured)
    (r : Algebra.adjoin ℂ (Set.range x)) :
    constantCoeff (taylorMap w (α r)) = e r := by
  let c : MvPowerSeries (Fin 3) ℂ →ₐ[ℂ] ℂ :=
    { constantCoeff with commutes' := fun a => constantCoeff_C a }
  suffices hh : c.comp ((taylorMap w).comp α) = e from DFunLike.congr_fun hh r
  obtain ⟨f,D,hc,h₀,_,_,he⟩ := h.chart
  apply AlgHom.adjoin_ext
  rintro _ ⟨i,rfl⟩
  have ht := taylor_center (f:=fun u => f u i)
    (fun u hu => (continuous_apply i).continuousAt.comp (hc u hu)) (fun v => he v i) w
  exact ht.trans (congrFun h₀ i)

omit [CharZero M] in
theorem ImmersedAt.rank (h : ImmersedAt e α) (w : punctured) :
    Function.Injective ((onLabels (affineLabel ℂ x)).comp
      (tangentImage ((taylorMap w).comp α))) := by
  obtain ⟨f,D,hc,_,hd,hi,he⟩ := h.chart
  have hh (v : Fin 3 → ℂ) : onLabels (affineLabel ℂ x)
      (tangentImage ((taylorMap w).comp α) v) = D v := by
    funext i
    exact taylor_linear (f:=fun u => f u i)
      (fun u hu => (continuous_apply i).continuousAt.comp (hc u hu)) (fun v => he v i)
      (hasFDerivAt_pi'.mp hd i) w v
  intro u v huv
  exact hi ((hh u).symm.trans (huv.trans (hh v)))

theorem ImmersedAt.first (h : ImmersedAt e α) (hx : RootLabels a b z x)
    (hf : (univ.image (e ∘ affineLabel ℂ x)).card = 4) :
    ∃ l, ∀ w, FirstOrderChart e ((taylorMap w).comp α) l := by
  obtain ⟨u,hu⟩ := log_nonempty
  let w := expThree ⟨u,hu⟩
  obtain ⟨l,hl⟩ := marked_jacobian hx hf (h.center w) (h.rank w)
  refine ⟨l,fun v => ?_⟩
  have he : taylorMap v = taylorMap w := AlgHom.ext fun F => taylor_independent v w F
  rwa [he]

end Septic.QuarticMotion

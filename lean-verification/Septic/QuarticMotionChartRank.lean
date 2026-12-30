import Septic.QuarticMotionDiscMap

/-! Записка 62. §9. Обратная аналитическая карта даёт дифференциал ранга три после сжатия. -/
namespace Septic.QuarticMotion
open Set Function Metric
open scoped Classical Topology
variable {R M : Type} [CommRing R] [Algebra ℂ R] [Field M] [Algebra R M]
    {U : Set (Fin 3 → ℂ)} {c : ℂ} {χ : (Fin 3 → ℂ) → R →ₐ[ℂ] ℂ}

variable {J : Type} [Fintype J] {f : (Fin 3 → ℂ) → J → ℂ} {g : (J → ℂ) → Fin 3 → ℂ}

theorem left_chart_rank (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g (f 0))
    (h : ∀ᶠ u in 𝓝 0, g (f u) = u) : Injective (fderiv ℂ f 0) := by
  have hh : g ∘ f =ᶠ[𝓝 0] id := h
  have he := hh.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp _ hg hf,fderiv_id] at he
  intro u v huv
  have hh' : (fderiv ℂ g (f 0)).comp (fderiv ℂ f 0) u =
      (fderiv ℂ g (f 0)).comp (fderiv ℂ f 0) v := congrArg (fderiv ℂ g (f 0)) huv
  rw [he] at hh'
  exact hh'

theorem smaller_rank (hf : DifferentiableAt ℂ f 0) (hi : Injective (fderiv ℂ f 0))
    (hn : c ≠ 0) :
    ∃ D : (Fin 3 → ℂ) →L[ℂ] (J → ℂ),
      HasFDerivAt (fun v => f (c • v)) D 0 ∧ Injective D := by
  let D := fderiv ℂ f 0
  have ht : HasFDerivAt f D (scaleChart c 0) := by
    rw [map_zero]
    exact hf.hasFDerivAt
  refine ⟨D.comp (scaleChart c),ht.comp _ (scaleChart c).hasFDerivAt,?_⟩
  intro u v he
  have hh : c • u = c • v := hi he
  exact smul_right_injective _ hn hh

end Septic.QuarticMotion

import Septic.QuarticMotionChartRank

/-! Записка 62. §9. Параметризация меньшего полидиска и касательное отображение в центре. -/
namespace Septic.QuarticMotion
open Set Function Metric
open scoped Classical Topology
variable {R M : Type} [CommRing R] [Algebra ℂ R] [Field M] [Algebra R M]
    {U : Set (Fin 3 → ℂ)} {c : ℂ} {χ : (Fin 3 → ℂ) → R →ₐ[ℂ] ℂ}

variable {J : Type} [Fintype J] {f : (Fin 3 → ℂ) → J → ℂ} {g : (J → ℂ) → Fin 3 → ℂ}

theorem small_parametrization (ho : U ∈ 𝓝 (0 : Fin 3 → ℂ))
    (hf : ∀ u ∈ U, DifferentiableAt ℂ f u)
    (hg : DifferentiableAt ℂ g (f 0)) (h : ∀ᶠ u in 𝓝 0, g (f u) = u)
    (hc : InChart c U) (hn : c ≠ 0) :
    ∃ D : (Fin 3 → ℂ) →L[ℂ] (J → ℂ),
      (∀ u ∈ unitPoly, ContinuousAt (fun v => f (c • v)) u) ∧
      HasFDerivAt (fun v => f (c • v)) D 0 ∧ Injective D := by
  have ht := hf 0 (mem_of_mem_nhds ho)
  obtain ⟨D,hd,hi⟩ := smaller_rank ht (left_chart_rank ht hg h) hn
  refine ⟨D,fun u hu => ?_,hd,hi⟩
  exact (hf _ (hc (poly_closed hu))).continuousAt.comp (scaleChart c).continuous.continuousAt

end Septic.QuarticMotion

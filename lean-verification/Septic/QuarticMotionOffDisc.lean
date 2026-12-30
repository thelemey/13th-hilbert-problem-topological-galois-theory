import Septic.QuarticMotionAnalyticEnumeration

/-! Записка 62. §9. На меньшем полидиске сохраняется отсутствие ветвления вне координатных плоскостей. -/
namespace Septic.QuarticMotion
open Set Function Metric
open scoped Classical Topology
variable {R M : Type} [CommRing R] [Algebra ℂ R] [Field M] [Algebra R M]
    {U : Set (Fin 3 → ℂ)} {c : ℂ} {χ : (Fin 3 → ℂ) → R →ₐ[ℂ] ℂ}

theorem OffAxes.unbranched (h : OffAxes χ M U) (hχ : RegularOnChart χ U)
    (hc : InChart c U) (hn : c ≠ 0) : Unbranched (discMap hχ hc).toRingHom M := by
  intro z
  obtain ⟨H⟩ := h (c • z.val) (hc (punctured_closed z))
    (fun i => mul_ne_zero hn (z.property i).1)
  exact H.pull hχ hc

end Septic.QuarticMotion

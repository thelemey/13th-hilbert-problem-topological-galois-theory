import Mathlib.Topology.Covering

/-! Записка 62. §9. Образ непрерывного локального сечения накрытия содержит окрестность каждой своей точки. -/
namespace Septic.QuarticMotion
open Filter Set Function Topology
open scoped Classical Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}

theorem section_near {U : Set X} (hp : IsCoveringMap p) (hU : IsOpen U)
    (t : U → Y) (ht : Continuous t) (he : ∀ u, p (t u) = u.val) (x : U) :
    Set.range t ∈ 𝓝 (t x) := by
  obtain ⟨e,he',hh⟩ := hp.isLocalHomeomorph (t x)
  have heq : p (t x) = x.val := he x
  have hoff := hU.isOpenMap_subtype_val _ (e.open_source.preimage ht)
  have hx : p (t x) ∈ Subtype.val '' (t ⁻¹' e.source) := ⟨x,he',heq.symm⟩
  filter_upwards [e.open_source.mem_nhds he',hp.continuous.continuousAt
    (hoff.mem_nhds hx)] with y hy hy'
  obtain ⟨u,hu,hu'⟩ := hy'
  exact ⟨u,e.injOn hu hy (by rw [← hh,he];exact hu')⟩

end Septic.QuarticMotion

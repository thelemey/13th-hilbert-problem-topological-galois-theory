import Septic.QuarticMotionFiniteGraphs

/-! Записка 62. §9. Конечное накрытие из локального перечисления всех листов. -/
namespace Septic.QuarticMotion
open Set Function Topology
open scoped Classical
variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace I] [DiscreteTopology I] [Finite I]
    {p : Y → X} {s : I → X → Y}

theorem even_graphs {U : Set X} {x : X} (hp : Continuous p) (hU : IsOpen U) (hx : x ∈ U)
    (t : I → U → Y) (hc : ∀ i, Continuous (t i)) (he : ∀ i u, p (t i u) = u.val)
    (hu : ∀ (y : Y) (hy : p y ∈ U), ∃! i, t i ⟨p y,hy⟩ = y) :
    IsEvenlyCovered p x (p ⁻¹' {x}) ∧ Finite {y : Y // p y = x} := by
  let q : (p ⁻¹' U) → U := fun y => ⟨p y.val,y.property⟩
  let g : I → U → (p ⁻¹' U) := fun i u => ⟨t i u,by
    change p (t i u) ∈ U
    rw [he]
    exact u.property⟩
  have hq : Continuous q := (hp.comp continuous_subtype_val).subtype_mk _
  have hg (i : I) : Continuous (g i) := (hc i).subtype_mk _
  have hh (i : I) (u : U) : q (g i u) = u := Subtype.ext (he i u)
  have hs (y : p ⁻¹' U) : ∃! i, g i (q y) = y := by
    obtain ⟨i,hi,hj⟩ := hu y.val y.property
    exact ⟨i,Subtype.ext hi,fun j h => hj j (congrArg Subtype.val h)⟩
  obtain ⟨H,hH⟩ := finite_sections_product hq hg hh hs
  have hm : IsEvenlyCovered p x I :=
    ⟨inferInstance,U,hx,hU,hU.preimage hp,H,fun y => congrArg Subtype.val (hH y)⟩
  exact ⟨hm.to_isEvenlyCovered_preimage,Finite.of_surjective _ hm.fiberHomeomorph.surjective⟩

end Septic.QuarticMotion

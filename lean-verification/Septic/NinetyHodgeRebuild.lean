import Septic.NinetyHodgeMinors

/-! Записка 52. §4. Восстановление внешнего тензора по 35 координатам. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical TensorProduct
namespace Hodge
open exteriorPower
variable {k : Type} [Field k]

noncomputable def axisWedge (k : Type) [Field k] (T : LabelSet 3) : Exterior k :=
  ιMulti k 3 (project k ∘ Ninety.axes k T)

noncomputable def rebuild (k : Type) [Field k] : Tensor k →ₗ[k] Exterior k where
  toFun f := ∑ T, f (triLabels T 0) (triLabels T 1) (triLabels T 2) • axisWedge k T
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum,MulAction.mul_smul]

theorem ordered_ext {N : Type} [AddCommGroup N] [Module k N]
    {f g : Ambient k [⋀^Fin 3]→ₗ[k] N}
    (h : ∀ T, f (Ninety.axes k T) = g (Ninety.axes k T)) : f = g := by
  apply (Pi.basisFun k Label).ext_alternating
  intro w hw
  obtain ⟨T,σ,rfl⟩ := triple_perm w hw
  change f (Ninety.axes k T ∘ σ) = g (Ninety.axes k T ∘ σ)
  rw [AlternatingMap.map_perm,AlternatingMap.map_perm,h]

theorem projected_expansion (v : Fin 3 → Ambient k) :
    ιMulti k 3 (project k ∘ v) = ∑ T, triCoord k T v • axisWedge k T := by
  let f := (ιMulti k 3).compLinearMap (project k)
  let g : Ambient k [⋀^Fin 3]→ₗ[k] Exterior k := ∑ T,
    (LinearMap.toSpanSingleton k (Exterior k) (axisWedge k T)).compAlternatingMap (triCoord k T)
  have hg (w : Fin 3 → Ambient k) : g w = ∑ T, triCoord k T w • axisWedge k T := by
    let A (T : LabelSet 3) :=
      (LinearMap.toSpanSingleton k (Exterior k) (axisWedge k T)).compAlternatingMap (triCoord k T)
    suffices ∀ S : Finset (LabelSet 3), (∑ T ∈ S, A T) w = ∑ T ∈ S, triCoord k T w • axisWedge k T
      from this univ
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,AlternatingMap.add_apply,ih]
      rfl
  have he : f = g := by
    apply ordered_ext
    intro T
    change axisWedge k T = _
    simp [hg,triCoord_axes]
  exact (DFunLike.congr_fun he v).trans (hg v)

theorem read_ordered (v : Fin 3 → standard k) (T : LabelSet 3) :
    components k (ιMulti k 3 v) (triLabels T 0) (triLabels T 1) (triLabels T 2) =
      triCoord k T ((standard k).subtype ∘ v) := by
  rw [components_pure,triCoord_eq]
  have he : ![triLabels T 0,triLabels T 1,triLabels T 2] = ⇑(triLabels T) := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  rfl

theorem rebuild_left (w : Exterior k) : rebuild k (components k w) = w := by
  have he : (rebuild k).comp (components k) = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change rebuild k (components k (ιMulti k 3 v)) = ιMulti k 3 v
    have hh : project k ∘ ((standard k).subtype ∘ v) = v :=
      funext fun _ => project_subtype _
    simp only [rebuild,LinearMap.coe_mk,AddHom.coe_mk,read_ordered,← projected_expansion,hh]
  exact LinearMap.congr_fun he w

end Hodge

end Septic.Ninety

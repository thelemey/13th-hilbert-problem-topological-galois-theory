import Septic.PriceEquivariantValues

/-! Записка 58. §4. Коэффициенты интерполяции принадлежат пересечению поля значений и поля определения. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1200000
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G]
    {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G} {u w : G → M}
open Polynomial Lagrange
variable [Fintype G]

omit [Group G] in
theorem interpolation_field (hi : Function.Injective w)
    (hw : ∀ g, w g ∈ L) (hu : ∀ g, u g ∈ L) (j : ℕ) :
    (interpolate univ w u).coeff j ∈ L := by
  let y (g : G) : L := ⟨w g,hw g⟩
  let z (g : G) : L := ⟨u g,hu g⟩
  have hy : Function.Injective y := fun _ _ he => hi (congrArg L.val he)
  let P := interpolate univ y z
  have he : P.map L.val.toRingHom = interpolate univ w u := by
    refine eq_interpolate_of_eval_eq u hi.injOn ?_ ?_
    · exact degree_map_le.trans_lt (degree_interpolate_lt z hy.injOn)
    intro i _
    change (P.map L.val.toRingHom).eval (L.val.toRingHom (y i)) = _
    rw [eval_map,eval₂_at_apply,show P = interpolate univ y z from rfl,eval_interpolate_at_node z hy.injOn (mem_univ i)]
    rfl
  rw [← he,coeff_map]
  exact (P.coeff j).property

theorem Aligned.coeff [CharZero M] [IsAlgClosed M] (hw : Aligned π w) (hu : Aligned π u)
    (hi : Function.Injective w) (j : ℕ) :
    (interpolate univ w u).coeff j ∈ E := by
  apply fixed_over
  intro σ
  let f := σ.toRingEquiv.toRingHom
  have he : (interpolate univ w u).map f = interpolate univ w u := by
    refine eq_interpolate_of_eval_eq u hi.injOn
      (degree_map_le.trans_lt (degree_interpolate_lt u hi.injOn)) ?_
    intro g _
    obtain ⟨i,rfl⟩ := (Equiv.mulLeft (π σ)).surjective g
    rw [Equiv.coe_mulLeft,← hw σ]
    change (interpolate univ w u |>.map f).eval (f (w i)) = _
    rw [eval_map,eval₂_at_apply,eval_interpolate_at_node u hi.injOn (mem_univ i)]
    exact hu σ i
  change f ((interpolate univ w u).coeff j) = _
  rw [← coeff_map,he]

theorem interp_mem [CharZero M] [IsAlgClosed M] (hw : w ∈ modelOver L π)
    (hu : u ∈ modelOver L π) (hi : Function.Injective w) (j : ℕ) :
    ∃ c : L.comap E.val, algebraMap (L.comap E.val) M c = (interpolate univ w u).coeff j := by
  obtain ⟨hw',ha⟩ := mem_modelOver.mp hw
  obtain ⟨hu',hb⟩ := mem_modelOver.mp hu
  exact ⟨⟨⟨_,ha.coeff hb hi j⟩,interpolation_field hi hw' hu' j⟩,rfl⟩

end Septic.Price

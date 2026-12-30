import Septic.AmbientFixed
import Septic.CostSeparate
import Septic.TorusInterpolation

/-! Записка 58. §4. Алгебра функций на группе с заданным действием Галуа и полем значений. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1200000
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G]
    {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G} {u w : G → M}

def Aligned (π : (M ≃ₐ[E] M) → G) (u : G → M) : Prop :=
  ∀ (σ : M ≃ₐ[E] M) g, σ (u g) = u (π σ * g)

noncomputable def modelOver (L : IntermediateField k M) (π : (M ≃ₐ[E] M) → G) :
    Subalgebra (L.comap E.val) (G → M) where
  carrier := {u | (∀ g, u g ∈ L) ∧ Aligned π u}
  zero_mem' := ⟨fun _ => L.zero_mem,fun σ _ => map_zero σ⟩
  one_mem' := ⟨fun _ => L.one_mem,fun σ _ => map_one σ⟩
  add_mem' hu hw := ⟨fun g => L.add_mem (hu.1 g) (hw.1 g),fun σ g =>
    by simp only [Pi.add_apply,map_add,hu.2 σ g,hw.2 σ g]⟩
  mul_mem' hu hw := ⟨fun g => L.mul_mem (hu.1 g) (hw.1 g),fun σ g =>
    by simp only [Pi.mul_apply,map_mul,hu.2 σ g,hw.2 σ g]⟩
  algebraMap_mem' c := ⟨fun _ => c.property,fun σ _ => σ.commutes c.val⟩

theorem mem_modelOver : u ∈ modelOver L π ↔ (∀ g, u g ∈ L) ∧ Aligned π u := Iff.rfl

theorem shift_values (a : G) (hu : u ∈ modelOver L π) :
    (fun g => u (g*a)) ∈ modelOver L π := by
  obtain ⟨hl,hh⟩ := mem_modelOver.mp hu
  exact ⟨fun g => hl (g*a),fun σ g => (hh σ (g*a)).trans (congrArg u (mul_assoc _ _ _).symm)⟩

noncomputable def rightAction (L : IntermediateField k M) (π : (M ≃ₐ[E] M) → G) :
    G →* (modelOver L π ≃ₐ[L.comap E.val] modelOver L π) where
  toFun a :=
    { toFun := fun f => ⟨_,shift_values a f.property⟩
      invFun := fun f => ⟨_,shift_values a⁻¹ f.property⟩
      left_inv := fun f => Subtype.ext (funext fun b =>
        show f.val (b*a⁻¹*a) = f.val b by rw [inv_mul_cancel_right])
      right_inv := fun f => Subtype.ext (funext fun b =>
        show f.val (b*a*a⁻¹) = f.val b by rw [mul_inv_cancel_right])
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_one' := by
    apply AlgEquiv.ext
    intro f
    exact Subtype.ext (funext fun g => show f.val (g*1) = f.val g by rw [mul_one])
  map_mul' a b := by
    apply AlgEquiv.ext
    intro f
    exact Subtype.ext (funext fun g => show f.val (g*(a*b)) = f.val (g*a*b) by rw [mul_assoc])

end Septic.Price

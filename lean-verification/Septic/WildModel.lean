import Septic.WildCompatibility
import Septic.WildSuccessor

/-! Записка 56. §4. Совместное продолжение двух действий. Сохранение препятствия при произвольной ветви. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField HasseWitt IsLocalRing
open scoped Classical IntermediateField
variable {M N : Type} [Field M] [Field N] [Algebra M N]
    {V : ValuationSubring M} {W : ValuationSubring N}
    {b : M} {y : N} {u : Resid V} {z : Resid W}
open Frobenius
variable {C k : Type} [Field C] [Field k] [Algebra C M] [Algebra k (Resid V)]
    {σ : A7 →* (M ≃ₐ[C] M)} {τ : A7 →* (Resid V ≃ₐ[k] Resid V)}

structure Model (V : ValuationSubring M) [Algebra k (Resid V)]
    (σ : A7 →* (M ≃ₐ[C] M)) (τ : A7 →* (Resid V ≃ₐ[k] Resid V)) : Prop where
  curve : CurveField k (Resid V)
  vanishes : Vanishes τ
  compatible : ∀ g a t, Reduces V a t → Reduces V (σ g a) (τ g t)

variable (m : Model V σ τ)
    [Algebra C N] [IsScalarTower C M N]
    [Algebra (Resid V) (Resid W)] [Algebra k (Resid W)] [IsScalarTower k (Resid V) (Resid W)]
    [IsAlgClosed k] [CharP (Resid V) 17] [CharP (Resid W) 17]
    (hv : ExtendsPlace V W (algebraMap (Resid V) (Resid W)))
    (hb : Reduces V b u) (hf : ∀ g, σ g b = b) (hu : SimplePoles k u)
    (hy : y^17-y = algebraMap M N b) (hg : M⟮y⟯ = ⊤)
include m hb hf

omit [CharP (Resid V) 17] [IsAlgClosed k] in
theorem Model.fixed (g : A7) : τ g u = u := by
  have he := m.compatible g b u hb
  rw [hf] at he
  exact he.unique hb

include hv hu hy hg

set_option maxHeartbeats 600000 in
theorem Model.extend :
    minpoly M y = stepPoly b ∧ finrank M N = 17 ∧ finrank (Resid V) (Resid W) = 17 ∧
    ∃ (β : A7 →* (N ≃ₐ[C] N)) (γ : A7 →* (Resid W ≃ₐ[k] Resid W)) (z : Resid W),
      Model W β γ ∧ Reduces W y z ∧ SimplePoles k z ∧
      (∀ g a, β g (algebraMap M N a) = algebraMap M N (σ g a)) ∧ (∀ g, β g y = y) ∧
      (∀ g a, γ g (algebraMap (Resid V) (Resid W) a) =
        algebraMap (Resid V) (Resid W) (τ g a)) ∧ (∀ g, γ g z = z) := by
  obtain ⟨z,hr,hz⟩ := reduce_step (hv.map hb) hy
  have hi := hu.irreducible m.curve
  obtain ⟨hd,hm,hs,hn⟩ := saturated_step hv hy hg hz hi
  obtain ⟨β,he,hβ⟩ := lift_action hg σ hm hf
  obtain ⟨γ,hj,hγ⟩ := lift_action hs τ (step_minpoly hz hs hn) (m.fixed hb hf)
  obtain ⟨H,_,hp,ht⟩ := successor hz hs m.curve τ hu γ hj hγ m.vanishes
  exact ⟨hm,hd,hn,β,γ,z,⟨H,ht,compatible_step hv hy hg hz hi σ τ m.compatible
    β γ he hj hr hβ hγ⟩,hr,hp,he,hβ,hj,hγ⟩

end Septic.Wild

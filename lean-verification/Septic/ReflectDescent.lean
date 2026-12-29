import Septic.SourceDescent
import Septic.ProjectionRecovery
import Septic.GeometricFiber

/-! Записка 50. Оба шага спуска работают и в незамкнутом поле исходной задачи. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

variable {N : Type} [Field N] [Algebra k N]

theorem cross_transfer (j : M →ₐ[k] N) (h : FreeCross k t) : FreeCross k (j ∘ t) := by
  intro i a b c h₁ h₂ h₃ h₄ h₅ h₆ he
  apply h i a b c h₁ h₂ h₃ h₄ h₅ h₆
  apply (isAlgebraic_algHom_iff j j.injective).mp
  simpa only [cross,Function.comp_apply,map_div₀,map_mul,map_sub] using he

theorem mem_reflect (j : M →ₐ[k] N) {x : M} (h : j x ∈ D.map j) : x ∈ D := by
  obtain ⟨y,hy,he⟩ := h
  exact j.injective he ▸ hy

variable [CharZero k] [CharZero M]

theorem descend_over
    (ht : Function.Injective t) (hz : Function.Injective z) (hl : QuadMap t z)
    (rt : crossRank k t = 1) (rz : 3 ≤ crossRank k z) (h : FreeCross k t) :
    crossField k t ≤ crossField k z := by
  let j := IsScalarTower.toAlgHom k M (AlgebraicClosure M)
  have he := source_descent (j.injective.comp ht) (j.injective.comp hz) (hl.map j.toRingHom)
    ((crossRank_map j t).trans rt) (rz.trans_eq (crossRank_map j z).symm) (cross_transfer j h)
  change crossField k (j ∘ t) ≤ crossField k (j ∘ z) at he
  rw [cross_field_map,cross_field_map] at he
  exact fun x hx => mem_reflect j (he ⟨x,hx,rfl⟩)

theorem Projection.recover_over {p q : M}
    (h : Projection t z p q) (hi : Function.Injective t) (hj : Function.Injective z)
    (ht : ∀ i, t i ∈ D) (hz : crossField k z ≤ D) : p ∈ D ∧ q ∈ D := by
  let j := IsScalarTower.toAlgHom k M (AlgebraicClosure M)
  have hm (i) : j (t i) ∈ D.map j := ⟨_,ht i,rfl⟩
  have hc : crossField k (j ∘ z) ≤ D.map j := by
    rw [cross_field_map]
    exact map_mono j hz
  obtain ⟨hp,hq⟩ := (h.map j.toRingHom).recover_cross (j.injective.comp hi)
    (j.injective.comp hj) hm hc
  exact ⟨mem_reflect j hp,mem_reflect j hq⟩

end Septic.Descent

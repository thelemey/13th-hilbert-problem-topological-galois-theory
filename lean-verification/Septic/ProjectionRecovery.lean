import Septic.ProjectionRigid
import Septic.AlgebraicTarget
import Septic.ConjugateConfiguration
import Septic.AmbientFixed

/-! Записка 50. Координаты проекции принадлежат полю определения двух размеченных семёрок. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

variable {p q : M} {N : Type} [Field N]

theorem image_map (σ : M →+* N) (t : Label → M) (p q : M) :
    σ ∘ imageAt t p q = imageAt (σ ∘ t) (σ p) (σ q) := by
  funext i
  simp only [Function.comp_apply,imageAt,map_add,map_div₀,map_pow,map_sub]

theorem Projection.map (h : Projection t z p q) (σ : M →+* N) :
    Projection (σ ∘ t) (σ ∘ z) (σ p) (σ q) := by
  refine ⟨?_,fun i => ?_,?_⟩
  · rw [← map_pow]
    exact σ.injective.ne h.regular
  · rw [Function.comp_apply,← map_add]
    exact (map_ne_zero_iff σ σ.injective).mpr (h.finite i)
  rw [← image_map]
  exact h.pair.map σ

theorem Projection.recover [IsAlgClosed M] [CharZero M]
    (h : Projection t z p q) (hi : Function.Injective t)
    (ht : ∀ i, t i ∈ D) (hz : ∀ i, z i ∈ D) : p ∈ D ∧ q ∈ D := by
  have he (σ : M ≃ₐ[D] M) : σ p = p ∧ σ q = q := by
    have hh := h.map σ.toRingEquiv.toRingHom
    rw [fixed_marks σ ht,fixed_marks σ hz] at hh
    exact hh.unique hi h
  exact ⟨fixed_over (fun σ => (he σ).1),fixed_over (fun σ => (he σ).2)⟩

theorem Projection.recover_cross [CharZero k] [CharZero M] [IsAlgClosed M]
    (h : Projection t z p q) (hi : Function.Injective t) (hj : Function.Injective z)
    (ht : ∀ i, t i ∈ D) (hz : crossField k z ≤ D) : p ∈ D ∧ q ∈ D := by
  obtain ⟨Z,_,he⟩ := finite_frame k hj
  have hh : Projection t (algebraMap (crossField k z) M ∘ Z) p q :=
    ⟨h.regular,h.finite,he.symm.trans h.pair⟩
  exact hh.recover hi ht (fun i => hz (Z i).property)

end Septic.Descent

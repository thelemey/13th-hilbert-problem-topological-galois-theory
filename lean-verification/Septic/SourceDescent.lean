import Septic.AmbientFixed
import Septic.UniqueSource

/-! Записка 50. Первое включение формулы (1) для произвольной квадратичной стрелки с нужными рангами. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

variable [CharZero k] [CharZero M] [IsAlgClosed M]

theorem source_descent
    (ht : Function.Injective t) (hz : Function.Injective z) (hl : QuadMap t z)
    (rt : crossRank k t = 1) (rz : 3 ≤ crossRank k z) (h : FreeCross k t) :
    crossField k t ≤ crossField k z := by
  let Y := crossField k z
  obtain ⟨w,_,hg⟩ := finite_frame k hz
  let Z := algebraMap Y M ∘ w
  have hw (i) : Z i ∈ Y := (w i).property
  have hi : Function.Injective Z := hg.injective hz
  have hr : 3 ≤ crossRank k Z := by
    unfold crossRank crossField
    rw [show normalized Z = normalized z from hg.normalized_eq]
    exact rz
  have hL : QuadMap t Z := hl.post hg
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  apply fixed_over
  intro σ
  have hR : QuadMap (σ ∘ t) Z := by
    have hh := hL.map σ.toRingEquiv.toRingHom
    rw [fixed_marks σ hw] at hh
    exact hh
  have hu : crossRank k (σ ∘ t) = 1 :=
    (crossRank_map (σ.restrictScalars k).toAlgHom t).trans rt
  have he := unique_source ht (σ.injective.comp ht) hi hL hR rt hu hr h
  rw [← normalized_image,he.normalized_eq]

theorem realized_descent [IsAlgClosed k]
    (ht : Function.Injective t) (hz : Function.Injective z) (hl : QuadMap t z)
    (rt : crossRank k t = 1) (rz : 3 ≤ crossRank k z) (h : Realizes k t) :
    crossField k t ≤ crossField k z :=
  source_descent ht hz hl rt rz (free_cross h ht)

end Septic.Descent

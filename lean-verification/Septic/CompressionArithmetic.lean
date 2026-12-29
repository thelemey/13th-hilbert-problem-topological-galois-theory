import Septic.CompressionStage

/-! Записка 50. Арифметическая часть теоремы 1 как следствие оценки для сжатия на кривую. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

variable {L : IntermediateField K M} {F₀ : IntermediateField k M}

theorem FieldDescent.arithmetic [Algebra.IsAlgebraic K M]
    (h : FieldDescent L E (crossField k t) (coordinates K (branchQuad B)) F₀)
    (ht : crossRank k t = 1)
    (lower : ∀ F, Compression L F (crossField k t) →
      6 ∣ extensionDegree K F ∧ 90 ≤ extensionDegree K F) :
    let F₁ := coordinates K (branchQuad B)
    let F := F₁ ⊓ (L.restrictScalars k ⊔ crossField k t)
    6 ∣ extensionDegree K F ∧ 90 ≤ extensionDegree K F ∧
    6 ∣ extensionDegree K F₁ ∧ 90 ≤ extensionDegree K F₁ := by
  intro F₁ F
  have hc : CurveField k (crossField k t) := ⟨top_fg (fg_adjoin_of_finite (Set.finite_range _)),ht⟩
  obtain ⟨_,hs,n,hn,he⟩ := h.compressions hc (finite_coordinates _)
  obtain ⟨hd,hb⟩ := lower F hs
  refine ⟨hd,hb,?_,?_⟩
  · rw [show extensionDegree K F₁ = extensionDegree K F * n from he]
    exact dvd_mul_of_dvd_left hd _
  rw [show extensionDegree K F₁ = extensionDegree K F * n from he]
  exact hb.trans (Nat.le_mul_of_pos_right _ (mem_Icc.mp hn).1)

end Septic.Descent

import Septic.PositiveSeven
import Septic.IntrinsicCurve
import Septic.TraceFieldChain

/-! Записка 50. Внутреннее восстановление D из Y по подполям положительного рода. -/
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

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed M] [CharZero M]
    {C Y : IntermediateField k M} {L : IntermediateField K M} {F₀ F₁ : IntermediateField k M}

def LargestCurve (D Y : IntermediateField k M) : Prop :=
  D ≤ Y ∧ D.FG ∧ Algebra.trdeg k D = 1 ∧ 0 < gapGenus k D ∧
  ∀ C : IntermediateField k M, C ≤ Y → C.FG → Algebra.trdeg k C = 1 → 0 < gapGenus k C → C ≤ D

omit [IsAlgClosed M] [CharZero M] [CharZero k] [IsAlgClosed k] in
theorem LargestCurve.unique (h : LargestCurve D Y) (h' : LargestCurve C Y) : D = C :=
  le_antisymm (h'.2.2.2.2 D h.1 h.2.1 h.2.2.1 h.2.2.2.1)
    (h.2.2.2.2 C h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1)

omit [CharZero k] [IsAlgClosed M] in
theorem SevenOver.positive (hs : SevenOver E D) (hc : CurveField k D) :
    0 < gapGenus k D := by
  let J := E ⊓ D
  let V := extendScalars (show J ≤ D from inf_le_right)
  obtain ⟨_,⟨π⟩⟩ := hs
  exact positive_seven_over (F := k) (J := J) (M := V) hc π

theorem FieldDescent.largest (h : FieldDescent L E (crossField k t) F₁ F₀)
    (hd : crossRank k t = 1) (hr : Ruled (crossField k t) Y) :
    LargestCurve (crossField k t) Y := by
  have hf : (crossField k t).FG := fg_adjoin_of_finite (Set.finite_range _)
  exact ⟨hr.1,hf,hd,h.group.positive ⟨top_fg hf,hd⟩,
    fun _ hu hv hw hg => hr.contains hw hv hg hu⟩

end Septic.Descent

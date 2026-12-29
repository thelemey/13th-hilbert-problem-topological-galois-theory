import Septic.LargestCurve
import Septic.GenusTwoSeven

/-! Записка 50. Род восстановленной кривой не меньше двух. -/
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

variable [IsAlgClosed k] [CharZero k]
    {L : IntermediateField K M} {F₀ F₁ : IntermediateField k M}

theorem SevenOver.genus_two (hs : SevenOver E D) (hc : CurveField k D) :
    2 ≤ gapGenus k D := by
  let J := E ⊓ D
  let V := extendScalars (show J ≤ D from inf_le_right)
  obtain ⟨_,⟨π⟩⟩ := hs
  exact genus_two_seven_over (F := k) (J := J) (M := V) hc π

theorem FieldDescent.genus (h : FieldDescent L E (crossField k t) F₁ F₀)
    (hd : crossRank k t = 1) : 2 ≤ gapGenus k (crossField k t) :=
  h.group.genus_two ⟨top_fg (fg_adjoin_of_finite (Set.finite_range _)),hd⟩

end Septic.Descent

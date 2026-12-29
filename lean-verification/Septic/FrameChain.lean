import Septic.FrameTransport
import Septic.NormalChain

/-! Записка 50. Цепочка полей для конфигураций на произвольной полной ступени. -/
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

variable {L : IntermediateField K M} [IsGalois K L] [CharZero k] [CharZero M]
    [IsAlgClosed M] [Algebra.IsAlgebraic K M] {T : IntermediateField E M} [IsGalois E T]

set_option maxHeartbeats 850000 in
theorem frame_chain (ρ : A7 ≃* (L ≃ₐ[K] L)) (U : Label → L) (hρ : PermutesSeven ρ U)
    (π : A7 ≃* (T ≃ₐ[E] T)) {X Z Y : Label → T} (hp : PermutesSeven π X)
    (hz : PermutesSeven π Z) (hX : ∀ i, (U i).val = (X i).val)
    (hx : RootLabels a b c (T.val ∘ X)) (h₃ : crossRank k (T.val ∘ X) = 3)
    (hk : coeffField k a b c ≤ K) (hle : K ≤ E) (hm : E ⊓ L.restrictScalars k = K)
    {H : Frame E} {δ : E} {v : T} (ho : H.On X Y)
    (hc : RightChoice k (squared Y) Z (algebraMap E T δ) v)
    (hi : Function.Injective (squared Y)) (hr : 3 ≤ crossRank k (squared Y)) :
    let B := ambientFrame H
    let D := crossField k (T.val ∘ Z)
    let F₁ := coordinates K (branchQuad B)
    let F₀ := enlarge (coordinates K (entries B)) δ.val
    F₀ ≤ E ∧ FieldChain L D F₁ F₀ ∧ SevenOver F₁ D := by
  intro B D F₁ F₀
  letI : Algebra.IsAlgebraic E M := ⟨fun z =>
    IsAlgebraic.tower_top_of_subalgebra_le (show K.toSubalgebra ≤ E.toSubalgebra from hle)
      (show IsAlgebraic K z from Algebra.IsAlgebraic.isAlgebraic z)⟩
  have hb : coordinates K (entries B) ≤ E := ambient_frame_le H hle
  have ha := (ambient_paired π hp hz).lower hb
  obtain ⟨hw,hj,ht⟩ := ambient_right hc hi hr
  have h := field_chain (B := B) ρ U hρ hX hx hk
    (smaller_inter hm (base_coordinates K _) hb) ha h₃ (ambient_on ho) hw hj ht
  exact ⟨enlarge_le hb δ.property,h,seven_over ρ U hρ hX hx.inj (hw.inj hj)
    (ha.lower (critical_le K B)) h.base h.full h.inside⟩

end Septic.Descent

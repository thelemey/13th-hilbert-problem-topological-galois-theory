import Septic.CenterLe
import Septic.NormalMeet

/-! Записка 50. При несвязности с нормальным надполем достаточно присоединить Dᴳ. -/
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

variable [IsAlgClosed M] [CharZero M]
    {L N : IntermediateField K M} [IsGalois K L] [IsGalois K N] [IsGalois K M]
    {J : IntermediateField k M} {V : IntermediateField J M} [IsGalois J V]

theorem center_composite (ρ : A7 ≃* (L ≃ₐ[K] L)) (π : A7 ≃* (V ≃ₐ[J] V))
    (hn : ¬ L ≤ N) (hk : K ≤ E) (he : E ≤ N.restrictScalars k)
    (hj : E ⊓ V.restrictScalars k = J) (hd : V.restrictScalars k ≤ L.restrictScalars k ⊔ E) :
    E ⊓ (L.restrictScalars k ⊔ V.restrictScalars k) = K ⊔ J := by
  let R := L.restrictScalars k
  let W := N.restrictScalars k
  let D := V.restrictScalars k
  let F₂ := K ⊔ J
  let U := R ⊔ F₂
  have hj' : J ≤ E := hj.ge.trans inf_le_left
  have h₂ : F₂ ≤ E := sup_le hk hj'
  have hu : J ≤ U := le_sup_right.trans le_sup_right
  have hw : J ≤ W := hj'.trans he
  have hq : W ⊓ D = J := by
    refine le_antisymm ?_ (le_inf hw (base_le V))
    refine le_trans (le_inf ?_ inf_le_right) hj.le
    exact (inf_le_inf_left W hd).trans (normal_meet ρ hn hk he).le
  have hd' : D ≤ U := by
    refine center_le π hu hw hq ?_
    intro σ τ hs ht x hx
    let s : M ≃ₐ[K] M := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv)
      (fun a => hs _ ((show K ≤ U from le_sup_left.trans le_sup_right) a.property))
    let t : M ≃ₐ[K] M := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv)
      (fun a => ht _ (he (hk a.property)))
    have hr : R ≤ U := le_sup_left
    have hh : D ≤ R ⊔ W := hd.trans (sup_le_sup_left he R)
    exact commute_composite (L := L) (N := N) s t (fun z hz => hs _ (hr hz)) ht x (hh hx)
  have hc : R ⊔ D ≤ U := sup_le le_sup_left hd'
  exact le_antisymm ((inf_le_inf he hc).trans
    (normal_meet ρ hn (show K ≤ F₂ from le_sup_left) (h₂.trans he)).le)
    (le_inf h₂ (sup_le ((base_le L).trans le_sup_left) ((base_le V).trans le_sup_right)))

end Septic.Descent

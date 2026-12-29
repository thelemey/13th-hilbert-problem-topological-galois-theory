import Septic.SubgroupDegree

/-! Записка 50. Отрезок от F₂ до F_D. Сравнение с порядком подгруппы без условия нормальности F₀. -/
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

variable {L : IntermediateField K M} [IsGalois K L]

theorem middle_index (ρ : A7 ≃* (L ≃ₐ[K] L)) (hk : K ≤ E)
    (hi : E ⊓ L.restrictScalars k = K)
    (hc : (E ⊓ (L.restrictScalars k ⊔ D)) ⊔ L.restrictScalars k = L.restrictScalars k ⊔ D)
    [IsGalois (E ⊓ D : IntermediateField k M) (extendScalars (show E ⊓ D ≤ D from inf_le_right))]
    (π : let J := E ⊓ D
         let V := extendScalars (show J ≤ D from inf_le_right)
         A7 ≃* (V ≃ₐ[J] V)) :
    let F₂ := K ⊔ (E ⊓ D)
    let F := E ⊓ (L.restrictScalars k ⊔ D)
    F₂ ≤ F ∧ ∃ H : Subgroup A7, extensionDegree F₂ F = Nat.card H := by
  intro F₂ F
  let R := L.restrictScalars k
  have ha : K ≤ F₂ := le_sup_left
  have hb : F₂ ≤ F := sup_le (le_inf hk ((base_le L).trans le_sup_left))
    (inf_le_inf_left _ le_sup_right)
  have he : F ≤ E := inf_le_left
  have hh : F₂ ⊔ R ⊔ D = R ⊔ D :=
    le_antisymm (sup_le (sup_le (hb.trans inf_le_right) le_sup_left) le_sup_right)
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  refine ⟨hb,?_⟩
  rw [same_degree ρ ha hb (smaller_inter hi (ha.trans hb) he),hc,← hh]
  exact subgroup_degree (V := extendScalars (show E ⊓ D ≤ D from inf_le_right))
    π (show E ⊓ D ≤ F₂ ⊔ R from le_sup_right.trans le_sup_left)

end Septic.Descent

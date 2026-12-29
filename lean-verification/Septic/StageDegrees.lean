import Septic.FieldDegrees
import Septic.Stage

/-! Записка 50. При сохранении полной группы степень не меняется в композите. -/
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
variable {A B' : IntermediateField k M} {n : ℕ}
open Module

theorem eq_of_degree_one (h : E ≤ D) (hd : extensionDegree E D = 1) : E = D := by
  rw [degree_eq h,IntermediateField.finrank_eq_one_iff] at hd
  apply SetLike.ext
  intro x
  constructor
  · exact fun hx => h hx
  intro hx
  have hh : x ∈ extendScalars h := hx
  rw [hd] at hh
  obtain ⟨y,rfl⟩ := mem_bot.mp hh
  exact y.property

theorem degree_cancel (h : E ≤ D) (hl : D ≤ A) (he : E ≤ B') (hb : B' ≤ A)
    (hd : extensionDegree E D = n) (ha : extensionDegree B' A = n) (hn : 0 < n) :
    extensionDegree E B' = extensionDegree D A := by
  apply Nat.eq_of_mul_eq_mul_right hn
  conv_lhs => rw [← ha,degree_mul he hb]
  conv_rhs => rw [mul_comm,← hd,degree_mul h hl]

variable {L : IntermediateField K M} [IsGalois K L]

theorem full_degree (ρ : A7 ≃* (L ≃ₐ[K] L)) (he : K ≤ E)
    (hi : E ⊓ L.restrictScalars k = K) :
    extensionDegree E (E ⊔ L.restrictScalars k) = Nat.card A7 := by
  letI := stage_galois L he
  obtain ⟨π,_⟩ := stage_action ρ (fun _ => 0) (by intro g i; simp) he hi
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E (stageField L E)
  rw [← stageField_eq,degree_restrict,← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr π.toEquiv.symm

theorem stage_compare (ρ : A7 ≃* (L ≃ₐ[K] L)) (he : K ≤ E)
    (hi : E ⊓ L.restrictScalars k = K) (hl : L.restrictScalars k ≤ D)
    (hu : D ≤ E ⊔ L.restrictScalars k) (hd : extensionDegree (E ⊓ D) D = Nat.card A7) :
    (E ⊓ D) ⊔ L.restrictScalars k = D ∧
      extensionDegree (E ⊓ D) E = extensionDegree D (E ⊔ L.restrictScalars k) := by
  have hk := le_inf he ((base_le L).trans hl)
  have hi' : (E ⊓ D) ⊓ L.restrictScalars k = K :=
    le_antisymm ((inf_le_inf_right _ inf_le_left).trans hi.le) (le_inf hk (base_le L))
  have hv := full_degree ρ hk hi'
  have ha := full_degree ρ he hi
  refine ⟨?_,degree_cancel inf_le_right hu inf_le_left le_sup_left hd ha Nat.card_pos⟩
  have hs : (E ⊓ D) ⊔ L.restrictScalars k ≤ D := sup_le inf_le_right hl
  apply eq_of_degree_one hs
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A7))
  rw [mul_one,← hv,degree_mul le_sup_left hs,hd,hv]

end Septic.Descent

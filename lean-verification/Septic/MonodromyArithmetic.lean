import Septic.MonodromyDegrees
import Septic.CompressionStage

/-! Записка 53. §7. Следствие записки 50 после перехода к композитам с E. Оценка степени поля коэффициентов. -/
namespace Septic.Monodromy
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {K E D F₁ F₀ R B : IntermediateField k X} {L : IntermediateField K X}

variable [CharZero X]

theorem chain_change (h : FieldChain L D F₁ F₀)
    (hp : 0 < extensionDegree K F₁)
    (he : E ⊔ (F₁ ⊓ (L.restrictScalars k ⊔ D)) = E ⊔ R) :
    E ≤ E ⊔ R ∧ E ⊔ R ≤ E ⊔ F₁ ∧ E ⊔ F₁ ≤ E ⊔ F₀ ∧
    extensionDegree (E ⊔ R) (E ⊔ F₁) ≤ 3 ∧
    ThreeQuadratics (E ⊔ F₁) (E ⊔ F₀) ∧ extensionDegree (E ⊔ F₁) (E ⊔ F₀) ∣ 8 ∧
    extensionDegree E (E ⊔ F₀) ≤ 24 * extensionDegree E R := by
  let A := F₁ ⊓ (L.restrictScalars k ⊔ D)
  have hk : K ≤ A := le_sup_left.trans h.middle
  have ha : A ≤ F₁ := inf_le_left
  rw [← degree_mul hk ha] at hp
  have hb : extensionDegree (E ⊔ R) (E ⊔ F₁) ≤ 3 := by
    rw [← he]
    exact cubic_change E ha (Nat.pos_of_mul_pos_left hp) h.cubic
  have hl : E ⊔ R ≤ E ⊔ F₁ := by rw [← he];exact sup_le_sup_left ha _
  have hn : E ⊔ F₁ ≤ E ⊔ F₀ := sup_le_sup_left h.last _
  have ht := three_change E h.quadratics
  have hu := Nat.le_of_dvd (by decide : 0 < 8) ht.divides
  refine ⟨le_sup_left,hl,hn,hb,ht,ht.divides,?_⟩
  rw [← degree_mul (show E ≤ E ⊔ F₁ from le_sup_left) hn,
    ← degree_mul (show E ≤ E ⊔ R from le_sup_left) hl,degree_sup E R]
  calc
    _ ≤ extensionDegree E R * 3 * 8 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hu
    _ = _ := by ring

theorem coefficient_bound (h : FieldChain L D F₁ F₀)
    (hp : 0 < extensionDegree K F₁)
    (he : E ⊔ (F₁ ⊓ (L.restrictScalars k ⊔ D)) = E ⊔ R)
    (hb : B ≤ E) (hr : 0 < extensionDegree B R) :
    extensionDegree E (E ⊔ F₀) ≤ 24 * extensionDegree B R := by
  have hu := (chain_change h hp he).2.2.2.2.2.2
  exact hu.trans (Nat.mul_le_mul_left _ (degree_change hb hr))

end Septic.Monodromy

import Mathlib.NumberTheory.FrobeniusNumber

/-! Записка 04. §3. НОД длин орбит из НОК порядков стабилизаторов. -/
namespace Septic.CurveIndex
variable {X : Type} [Nonempty X]

theorem orbit_gcd (a b : X → ℕ) {n e : ℕ} (hn : 0 < n)
    (hab : ∀ x, a x * b x = n) (he : ∀ m : ℕ, e ∣ m ↔ ∀ x, b x ∣ m) :
    Nat.setGcd (Set.range a) = n / e := by
  let d := Nat.setGcd (Set.range a)
  have hd (x) : d ∣ a x := Nat.setGcd_dvd_of_mem ⟨x,rfl⟩
  have he' : e ∣ n := (he n).mpr fun x => ⟨a x,(hab x).symm.trans (mul_comm _ _)⟩
  apply Nat.dvd_antisymm
  · obtain ⟨x⟩ := ‹Nonempty X›
    have hu : d ∣ n := (hd x).trans ⟨_,(hab x).symm⟩
    change d ∣ n / e
    rw [Nat.dvd_div_iff_mul_dvd he',mul_comm,← Nat.dvd_div_iff_mul_dvd hu,he]
    intro y
    rw [Nat.dvd_div_iff_mul_dvd hu,← hab y]
    exact Nat.mul_dvd_mul_right (hd y) _
  rw [Nat.dvd_setGcd_iff]
  rintro _ ⟨x,rfl⟩
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_dvd_of_pos he' hn)
  rw [Nat.div_mul_cancel he']
  have hb : b x ∣ e := (he e).mp (dvd_refl _) x
  rw [← hab x]
  exact Nat.mul_dvd_mul_left (a x) hb

end Septic.CurveIndex

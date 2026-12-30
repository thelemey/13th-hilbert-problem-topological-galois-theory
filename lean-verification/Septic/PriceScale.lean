import Septic.PriceSections

/-! Записка 58. §2. Нормировка старшего коэффициента и изменение оценок главным дивизором. -/
namespace Septic.Price
open MvPolynomial Finset Module
open scoped Classical
variable {k D ι Γ B : Type} [Field k] [Field D] [Algebra k D]
    [LinearOrderedCommGroupWithZero Γ] {p : MvPolynomial ι D}

theorem scale (m : MonomialOrder ι) (hp : p ≠ 0) :
    ∃ (q : MvPolynomial ι D) (a : D), a ≠ 0 ∧ p = C a * q ∧ m.leadingCoeff q = 1 ∧
      ∀ r, p ∣ r ↔ q ∣ r := by
  let a := m.leadingCoeff p
  have hn : a ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hp
  let q := C (a⁻¹) * p
  have he : p = C a * q := by
    rw [show q = C (a⁻¹) * p from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  refine ⟨q,a,hn,he,?_,fun r => ?_⟩
  · have hc : (C (a⁻¹) : MvPolynomial ι D) ≠ 0 := by
      intro hz
      have hh := congrArg (coeff 0) hz
      rw [coeff_zero_C,coeff_zero] at hh
      exact inv_ne_zero hn hh
    have hl : m.leadingCoeff (C (a⁻¹) : MvPolynomial ι D) = a⁻¹ := by
      rw [MonomialOrder.leadingCoeff,m.degree_C,coeff_zero_C]
    rw [show q = C (a⁻¹) * p from rfl,m.leadingCoeff_mul hc hp,hl]
    exact inv_mul_cancel₀ hn
  have hs : q ∣ p := ⟨C a,he.trans (mul_comm _ _)⟩
  exact ⟨hs.trans,fun h => (show p ∣ q from dvd_mul_left _ _).trans h⟩

theorem Size.scale {v : Valuation D Γ} {d : Γ} (hs : Size p v d) (a : D) :
    Size (C a * p) v (v a * d) := by
  constructor
  · intro t
    rw [coeff_C_mul,map_mul]
    exact mul_le_mul_of_nonneg_left (hs.1 t) zero_le'
  obtain ⟨t,ht⟩ := hs.2
  exact ⟨t,by rw [coeff_C_mul,map_mul,ht]⟩

end Septic.Price

import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Записка 62. §9. Конечная однородная часть формального ряда и её произведение. -/
namespace Septic.QuarticMotion
open MvPowerSeries Finset
open scoped Classical
variable {k : Type} [Field k] {p q : ℕ} {f g : MvPowerSeries (Fin 3) k}

noncomputable def piece (p : ℕ) (f : MvPowerSeries (Fin 3) k) : MvPolynomial (Fin 3) k :=
  ∑ d ∈ (Finsupp.finite_of_degree_le (σ:=Fin 3) p).toFinset,
    MvPolynomial.monomial d (coeff d (homogeneousComponent p f))

theorem piece_coe (p : ℕ) (f : MvPowerSeries (Fin 3) k) :
    (piece p f : MvPowerSeries (Fin 3) k) = homogeneousComponent p f := by
  ext d
  rw [MvPolynomial.coeff_coe,piece,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  let s := Finsupp.finite_of_degree_le (σ:=Fin 3) p
  by_cases hd : d.degree ≤ p
  · rw [sum_eq_single_of_mem d (s.mem_toFinset.mpr hd)]
    · simp
    intro b _ hn
    simp [hn]
  rw [sum_eq_zero,coeff_homogeneousComponent,if_neg (ne_of_gt (not_le.mp hd))]
  intro b hb
  have hn : b ≠ d := by rintro rfl; exact hd (s.mem_toFinset.mp hb)
  simp [hn]

theorem piece_homogeneous (p : ℕ) (f : MvPowerSeries (Fin 3) k) :
    (piece p f).IsHomogeneous p := by
  intro d hd
  suffices d.degree = p by rw [Finsupp.degree_eq_weight_one] at this; exact this
  by_contra hn
  apply hd
  rw [← MvPolynomial.coeff_coe,piece_coe,coeff_homogeneousComponent,if_neg hn]

theorem piece_add (p : ℕ) (f g : MvPowerSeries (Fin 3) k) :
    piece p (f+g) = piece p f + piece p g := by
  apply MvPolynomial.coe_injective (Fin 3) k
  rw [MvPolynomial.coe_add,piece_coe,piece_coe,piece_coe,map_add]

theorem series_piece_mul (hf : p ≤ f.order) (hg : q ≤ g.order) :
    piece (p+q) (f*g) = piece p f * piece q g := by
  apply MvPolynomial.coe_injective (Fin 3) k
  rw [MvPolynomial.coe_mul,piece_coe,piece_coe,piece_coe,
    homogeneousComponent_mul_of_le_order hf hg]

end Septic.QuarticMotion

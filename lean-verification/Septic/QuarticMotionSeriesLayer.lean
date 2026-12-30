import Septic.QuarticMotionSeriesPiece

/-! Записка 62. §9. Обнаружение порядка по однородной части в общей точке плоскости. -/
namespace Septic.QuarticMotion
open MvPowerSeries Finset
open scoped Classical ENat
variable {k : Type} [Field k] {p q : ℕ} {f g : MvPowerSeries (Fin 3) k}

theorem piece_polynomial {P : MvPolynomial (Fin 3) k} (h : P.IsHomogeneous p) :
    piece p (P : MvPowerSeries (Fin 3) k) = P := by
  apply MvPolynomial.coe_injective (Fin 3) k
  rw [piece_coe]
  ext d
  rw [coeff_homogeneousComponent,MvPolynomial.coeff_coe]
  split_ifs with he
  · rfl
  exact (h.coeff_eq_zero he).symm

theorem piece_constant (c : k) : piece 0 (C c) = MvPolynomial.C c := by
  rw [← MvPolynomial.coe_C]
  exact piece_polynomial (MvPolynomial.isHomogeneous_C _ c)

theorem piece_neg (p : ℕ) (f : MvPowerSeries (Fin 3) k) :
    piece p (-f) = -piece p f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← piece_add,neg_add_cancel]
  apply MvPolynomial.coe_injective (Fin 3) k
  rw [piece_coe,map_zero,MvPolynomial.coe_zero]

variable {P : Type} [Field P] [Algebra k P] {φ : MvPolynomial (Fin 3) k →ₐ[k] P}

def GeneralChart (φ : MvPolynomial (Fin 3) k →ₐ[k] P) :=
  ∀ (n : ℕ) (A : MvPolynomial (Fin 3) k), A.IsHomogeneous n → φ A = 0 → A = 0

theorem GeneralChart.exact (h : GeneralChart φ) (hf : p ≤ f.order) :
    φ (piece p f) ≠ 0 ↔ (p : ℕ∞) = f.order := by
  constructor
  · intro hn
    by_contra he
    have hz : piece p f = 0 := by
      apply MvPolynomial.coe_injective (Fin 3) k
      rw [piece_coe,MvPolynomial.coe_zero]
      exact homogeneousComponent_of_lt_order_eq_zero (lt_of_le_of_ne hf he)
    exact hn (by rw [hz,map_zero])
  intro he hz
  have hh := h p _ (piece_homogeneous p f) hz
  apply homogeneousComponent_of_order he
  rw [← piece_coe,hh,MvPolynomial.coe_zero]

end Septic.QuarticMotion

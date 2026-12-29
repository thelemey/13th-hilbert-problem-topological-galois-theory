import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring

/-! Записка 49, §7. Рациональное решение уравнения
2g v' - g' v = h при многочлене g без кратных корней
не имеет конечных полюсов. -/
namespace Septic.Deformation
open Polynomial
variable {F : Type} [Field F] [CharZero F] {g h P Q : F[X]}

theorem no_pole (hg : g ≠ 0) (hs : ∀ a : F, g.rootMultiplicity a ≤ 1)
    (hq : Q ≠ 0) (hc : IsCoprime P Q)
    (he : 2*g*(derivative P*Q-P*derivative Q) - derivative g*P*Q = h*Q^2)
    (a : F) : ¬ Q.IsRoot a := by
  intro ha
  have hm := (rootMultiplicity_pos hq).mpr ha
  let G := g * (Q * Q)
  have hn : G ≠ 0 := mul_ne_zero hg (mul_ne_zero hq hq)
  have hd : G.rootMultiplicity a = g.rootMultiplicity a + (Q.rootMultiplicity a +
      Q.rootMultiplicity a) := by
    unfold G at hn ⊢
    rw [rootMultiplicity_mul hn,rootMultiplicity_mul (mul_ne_zero hq hq)]
  have hr : G.IsRoot a := (rootMultiplicity_pos hn).mp (by omega)
  have hD : derivative G ≠ 0 := by
    intro hz
    have hh := eq_C_of_derivative_eq_zero hz
    have h0 := hr
    rw [hh] at h0
    have hz' : G.coeff 0 = 0 := by simpa [IsRoot] using h0
    exact hn (hh.trans (by rw [hz',map_zero]))
  have ht : P * derivative G = 2*derivative P * G - h * Q^3 := by
    simp only [G,derivative_mul]
    linear_combination -Q * he
  let n := G.rootMultiplicity a
  have hv : (X-C a)^n ∣ Q^3 := by
    have hs' := hs a
    refine dvd_trans (pow_dvd_pow _ (show n ≤ Q.rootMultiplicity a * 3 by unfold n; omega)) ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd Q a) 3
  have hp : IsCoprime (X-C a) P := hc.symm.of_isCoprime_of_dvd_left (dvd_iff_isRoot.mpr ha)
  have hw : (X-C a)^n ∣ derivative G := by
    apply hp.pow_left.dvd_of_dvd_mul_left
    rw [ht]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_rootMultiplicity_dvd G a) _)
      (dvd_mul_of_dvd_right hv _)
  have hh := (le_rootMultiplicity_iff hD).mpr hw
  rw [derivative_rootMultiplicity_of_root hr] at hh
  unfold n at hh
  omega

theorem denominator [IsAlgClosed F] (hg : g ≠ 0) (hs : ∀ a : F, g.rootMultiplicity a ≤ 1)
    (hq : Q ≠ 0) (hc : IsCoprime P Q)
    (he : 2*g*(derivative P*Q-P*derivative Q) - derivative g*P*Q = h*Q^2) :
    Q.natDegree = 0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root Q (by rw [degree_eq_natDegree hq]; simpa using hn)
  exact no_pole hg hs hq hc he a ha

end Septic.Deformation

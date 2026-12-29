import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-! Записка 49, §§2, 6. Закон на точках при выборе восьмой
точки за нуль. Коммутирование инволюций, точный порядок сдвига
и упрощение суммы в (4) не зависят от координат кривой. -/
namespace Septic.Quarter
variable {G : Type*} [AddCommGroup G] {Q R A H : G}

def reflect (Q P : G) : G := Q-P

theorem commute_iff :
    Function.Commute (reflect Q) (reflect R) ↔ (Q-R)+(Q-R) = 0 := by
  constructor
  · intro h
    have e := h 0
    simp only [reflect,sub_zero] at e
    rw [← neg_sub Q R] at e
    exact (eq_neg_iff_add_eq_zero).mp e
  · intro h P
    change Q-(R-P) = R-(Q-P)
    calc
      _ = (Q-R)+(Q-R)+(R-(Q-P)) := by abel
      _ = _ := by rw [h,zero_add]

theorem half_order (hc : Function.Commute (reflect Q) (reflect R))
    (hne : Q ≠ R) (hh : H+H = Q-R) : addOrderOf H = 4 := by
  apply addOrderOf_eq_prime_pow (p := 2) (n := 1)
  · rw [pow_one,two_smul,hh]
    exact sub_ne_zero.mpr hne
  · change (2 * 2) • H = 0
    rw [mul_smul,two_smul,two_smul,hh]
    exact commute_iff.mp hc

theorem centered_fibers (ha : A+A = Q) (hh : H+H = Q-R) (P : G) :
    reflect Q P-A = -(P-A) ∧ reflect R P-A+H = -(P-A+H) := by
  have hr : R = Q-(H+H) := by rw [hh]; abel
  rw [hr,← ha]
  unfold reflect
  constructor <;> abel

theorem sum_identity (hc : Function.Commute (reflect Q) (reflect R)) :
    2 • Q + 2 • R = 4 • Q := by
  calc
    _ = 4 • Q - ((Q-R)+(Q-R)) := by abel
    _ = _ := by rw [commute_iff.mp hc,sub_zero]

theorem common_target (H P T : G) :
    (T = P ∨ T = -P ∨ (T+H) = -(P+H) ∨ (T+H) = -(-P+H)) ↔
      (T = P ∨ T = -P ∨ T = -P-(H+H) ∨ T = P-(H+H)) := by
  rw [← eq_sub_iff_add_eq,← eq_sub_iff_add_eq,
    show -(P+H)-H = -P-(H+H) by abel,show -(-P+H)-H = P-(H+H) by abel]

end Septic.Quarter

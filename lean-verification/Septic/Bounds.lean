import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Численные следствия. Все входные оценки записаны как гипотезы.
В частности, этот файл не доказывает строгую геометрическую оценку из 22. -/
namespace Septic.Bounds

/-- 22, теорема 1. Убираем вычитание натуральных в показателе
отдельно, чтобы не потерять случай m ≤ c+2. -/
theorem multiplicity_gap {d m c : ℕ} (h : d < 3 * 2^(m-c-2)) :
    (5 ≤ d → c+3 ≤ m) ∧ (12 ≤ d → c+5 ≤ m) ∧ (24 ≤ d → c+6 ≤ m) := by
  have bound (k : ℕ) (hkm : m ≤ c+2+k) : d < 3 * 2^k :=
    h.trans_le <| Nat.mul_le_mul_left 3 <| Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    by_contra h'
    have := bound 0 (by omega)
    omega
  · intro hd
    by_contra h'
    have := bound 2 (by omega)
    omega
  · intro hd
    by_contra h'
    have := bound 3 (by omega)
    omega

/-- 23, §8. One row of the dimension count for a canonical summand.
d counts fields and e counts maps over one field. -/
def Row (d e m : ℕ) : Prop :=
  ∃ c : ℕ, min 2 e ≤ c ∧ 3*c ≤ m ∧ d < 3 * 2^(m-c-2)

theorem one_row {d e m : ℕ} (he : 0 < e) (hde : 24 ≤ d*e) (hr : Row d e m) :
    6 ≤ m ∧ (e ≤ 2 → 7 ≤ m) := by
  rcases hr with ⟨c,hc,hm,ho⟩
  have hh := multiplicity_gap ho
  by_cases h : e = 1
  · subst e
    rw [Nat.mul_one] at hde
    omega
  by_cases h' : e = 2
  · subst e
    omega
  omega

/-- 23, §8. Given the four geometric multiplicity estimates and
the extra independence for 14b and 15, obtain both bounds. -/
theorem four_rows {d e u v w z : ℕ} (he : 0 < e) (hde : 24 ≤ d*e)
    (hu : Row d e u) (hv : Row d e v) (hw : Row d e w) (hz : Row d e z)
    (hextra : 3 ≤ e → 9 ≤ w ∧ 9 ≤ z) :
    343 ≤ 6*u+14*v+14*w+15*z ∧ (3 ≤ e → 381 ≤ 6*u+14*v+14*w+15*z) := by
  have h₁ := one_row he hde hu
  have h₂ := one_row he hde hv
  have h₃ := one_row he hde hw
  have h₄ := one_row he hde hz
  omega

/-- 31, §2. Use integer arithmetic for 2g-2+r (it can be negative). -/
theorem component {g r : ℤ} (h : 4 ≤ max (2*g) (2*g-2+r)) :
    (g = 0 → 6 ≤ r) ∧ (g = 1 → 4 ≤ r) := by omega

/-- 32, §2. Consequences of the two bounds for the stabilizer
and for the variation of the marked configuration. -/
theorem directions {p q rank : ℕ} (hp : 0 < p) (h : 2*p+4 ≤ q)
    (hr : rank ≤ (q-6)/2) :
    6 ≤ q ∧ (q ≤ 7 → p = 1 ∧ rank = 0) ∧ (q ≤ 9 → p ≤ 2 ∧ rank ≤ 1) := by
  omega

/-- 38, §5. Equality at degree 14 forces all numerical witnesses. -/
theorem sheets {m dim eig cycles d : ℕ}
    (hm : 2 ≤ m) (hv : 6 ≤ dim) (he : dim ≤ eig)
    (hc : eig < cycles) (hd : m*cycles ≤ d) :
    14 ≤ d ∧ (d = 14 → m = 2 ∧ dim = 6 ∧ eig = 6 ∧ cycles = 7) := by
  have left := Nat.mul_le_mul_left m (show 7 ≤ cycles by omega)
  have right := Nat.mul_le_mul_right cycles hm
  omega

end Septic.Bounds

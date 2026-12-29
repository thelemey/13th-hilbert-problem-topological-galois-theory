import Septic.GradientWronskian
import Septic.GradientInfinity

/-! Записка 49, §7. Оценка степени вронскиана.
Используем тождество Эйлера, чтобы не разбирать отдельно
образ бесконечности относительно ветвления. -/
namespace Septic.Deformation
open Polynomial
variable {F : Type} [Field F] [CharZero F] {v u : F} {P Q B A R : F[X]} {n : ℕ}

omit [CharZero F] in
theorem binary_bound (v : F) (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ n) :
    (binary v P Q).natDegree ≤ 4*n := by
  unfold binary
  compute_degree
  omega

omit [CharZero F] in
theorem product_bound (hn : 0 < n) (ha : A.natDegree ≤ n) (hb : 0 < B.natDegree) :
    (A*derivative B).natDegree ≤ n+B.natDegree-1 ∧
    (4*derivative A*B).natDegree ≤ n+B.natDegree-1 := by
  constructor
  · exact natDegree_mul_le.trans (Nat.add_le_add ha (natDegree_derivative_le B) |>.trans (by omega))
  · rw [mul_assoc]
    exact natDegree_mul_le.trans (Nat.add_le_add
      (show (4 : F[X]).natDegree ≤ 0 by compute_degree!)
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_derivative_le A) (le_refl _))) |>.trans
        (by omega))

theorem wr_bound (h₀ : v ≠ 0) (h₁ : v+1 ≠ 0) (hr : R ≠ 0) (hw : wr P Q ≠ 0)
    (he : cubic u * R^2 = binary v P Q) : (wr P Q).natDegree ≤ R.natDegree := by
  let n := max P.natDegree Q.natDegree
  have hp : P.natDegree ≤ n := le_max_left _ _
  have hq : Q.natDegree ≤ n := le_max_right _ _
  have hn : 0 < n := by
    by_contra! h
    apply hw
    simp [wr,derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero (hp.trans h)),
      derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero (hq.trans h))]
  have hf : (cubic u).natDegree = 3 := by unfold cubic; compute_degree!
  have hh : (binary v P Q).natDegree = 3+2*R.natDegree := by
    rw [← he,natDegree_mul (cubic_ne u) (pow_ne_zero 2 hr),natDegree_pow,hf]
  have hb : 0 < (binary v P Q).natDegree := by omega
  have hu := binary_bound v hp hq
  have hd {G : F[X]} (hg : G.coeff (3*n) ≠ 0)
      (hm : (wr P Q*G).natDegree ≤ n+(binary v P Q).natDegree-1) :
      (wr P Q).natDegree ≤ R.natDegree := by
    have hg' := le_natDegree_of_ne_zero hg
    rw [natDegree_mul hw (show G ≠ 0 by rintro rfl; simp at hg)] at hm
    omega
  obtain ⟨hl,hr'⟩ := wr_gradient v P Q
  rcases full_gradient h₀ h₁ hp hq le_rfl hn with h|h
  · apply hd h
    rw [hl]
    exact natDegree_sub_le _ _ |>.trans (max_le (product_bound hn hq hb).1 (product_bound hn hq hb).2)
  · apply hd h
    rw [hr']
    exact natDegree_sub_le _ _ |>.trans (max_le (product_bound hn hp hb).2 (product_bound hn hp hb).1)

end Septic.Deformation

import Mathlib.GroupTheory.OrderOfElement

/-! Записка 04. §2, лемма 3. Таблица произведений для циклической нормальной подгруппы и её дополнения. -/
namespace Septic.CurveIndex
open scoped Classical
variable {G : Type} [Group G] {m n d : ℕ} {x y : G}

def liftWord (m n : ℕ) (x y : G) (i : Fin m × Fin n) : G := x ^ i.1.val * y ^ i.2.val

def wordProd (d : ℕ) (i j : Fin m × Fin n) : Fin m × Fin n :=
  (⟨(i.1.val+d^i.2.val*j.1.val) % m,Nat.mod_lt _ (Nat.zero_lt_of_lt i.1.isLt)⟩,
   ⟨(i.2.val+j.2.val) % n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.2.isLt)⟩)

theorem word_shift (h : y*x = x^d*y) (i j : ℕ) : y^i * x^j = x^(d^i*j) * y^i := by
  have he (r : ℕ) : y * x^r = x^(d*r) * y := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,h,← mul_assoc,← pow_add,Nat.mul_succ]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' y,mul_assoc,ih,← mul_assoc,he,mul_assoc,pow_succ' d,Nat.mul_assoc]

theorem liftWord_mul (hx : x^m = 1) (hy : y^n = 1) (h : y*x = x^d*y)
    (i j : Fin m × Fin n) :
    liftWord m n x y (wordProd d i j) = liftWord m n x y i * liftWord m n x y j := by
  simp only [liftWord,wordProd,← pow_eq_pow_mod _ hx,← pow_eq_pow_mod _ hy]
  rw [pow_add,pow_add,mul_assoc,mul_assoc (x ^ i.1.val) (y ^ i.2.val),
    ← mul_assoc (y ^ i.2.val),word_shift h,mul_assoc]

end Septic.CurveIndex

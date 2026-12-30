import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-! Записка 61, §6. Вариация коэффициентов вместе с параметрами
на кольце многочленов по вспомогательным переменным. -/
namespace Septic.Dominant
open MvPolynomial
noncomputable section
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n : ℕ}

abbrev A (n : ℕ) (M : Type) [Field M] := MvPolynomial (Fin n) M

def coefficient (n : ℕ) (D : Derivation k M M) : Derivation k (A n M) (A n M) where
  toFun p := Finsupp.mapRange D (map_zero D) p
  map_add' p q := by ext i; simp
  map_smul' t p := by ext i; simp
  map_one_eq_zero' := by
    ext i
    simp [coeff_one,apply_ite D]
  leibniz' p q := by
    let φ : A n M → A n M := fun p => Finsupp.mapRange D (map_zero D) p
    have hc (p : A n M) (i : Fin n →₀ ℕ) : coeff i (φ p) = D (coeff i p) :=
      coeff_mapRange _ _ _ _
    change φ (p*q) = p * φ q + q * φ p
    rw [mul_comm q]
    ext i
    simp only [hc,coeff_add,coeff_mul,map_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp [Derivation.leibniz,mul_comm]

theorem coefficient_C (D : Derivation k M M) (a : M) :
    coefficient n D (C a) = C (D a) := by
  ext i
  simp [coefficient,coeff_C,apply_ite D]

theorem coefficient_X (D : Derivation k M M) (i : Fin n) :
    coefficient n D (X i) = 0 := by
  ext j
  simp [coefficient,coeff_X',apply_ite D]

def lift (D : Derivation k M M) (j : Fin n) : Derivation k (A n M) (A n M) :=
  coefficient n D + (mkDerivation M (fun i => if i = j then (1 : A n M) else 0)).restrictScalars k

theorem lift_C (D : Derivation k M M) (j : Fin n) (a : M) :
    lift D j (C a) = C (D a) := by
  rw [lift,Derivation.add_apply,coefficient_C]
  exact (congrArg (C (D a) + ·) ((mkDerivation M (fun i => if i = j then (1 : A n M) else 0)).map_algebraMap a)).trans (add_zero _)

theorem lift_X (D : Derivation k M M) (i j : Fin n) :
    lift D j (X i) = if i = j then 1 else 0 := by
  simp [lift,coefficient_X]

def point (x : Fin n → M) (q : Fin n → Fin n → M) (i : Fin n) : A n M :=
  C (x i) + ∑ l, X l*C (q l i)

theorem origin (D : Derivation k M M) (x : Fin n → M) (q : Fin n → Fin n → M) (i j : Fin n) :
    constantCoeff (lift D j (point x q i)) = D (x i) + q j i := by
  simp [point,lift_C,Derivation.leibniz,lift_X,apply_ite constantCoeff]

end
end Septic.Dominant

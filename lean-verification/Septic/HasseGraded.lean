import Septic.HassePowers

/-! Записка 55. §5. Старший коэффициент при заданной верхней границе степени, в том числе при уменьшении степени. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {k : Type} [Field k] {p q : k[X]} {a b : k} {n m i : ℕ}

namespace InfinityChart

def Graded (p : k[X]) (n : ℕ) (a : k) := p.natDegree ≤ n ∧ p.coeff n = a

theorem graded_zero (n : ℕ) : Graded (0:k[X]) n 0 := by simp [Graded]

theorem graded_const (a : k) : Graded (C a) 0 a := by simp [Graded]

theorem graded_one : Graded (1:k[X]) 0 1 := by simpa using graded_const (1:k)

theorem Graded.add (h : Graded p n a) (h' : Graded q n b) :
    Graded (p + q) n (a+b) :=
  ⟨(natDegree_add_le _ _).trans (max_le h.1 h'.1),by rw [coeff_add,h.2,h'.2]⟩

theorem Graded.mul (h : Graded p n a) (h' : Graded q m b) :
    Graded (p * q) (n+m) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1),by
    rw [coeff_mul_add_eq_of_natDegree_le h.1 h'.1,h.2,h'.2]⟩

theorem Graded.scale (h : Graded p n a) (b : k) :
    Graded (C b * p) n (b*a) := by simpa only [zero_add] using (graded_const b).mul h

theorem Graded.raise (h : Graded (p * X^i) n a) :
    Graded (p * X^(i+1)) (n+1) a := by
  have he : Graded (X:k[X]) 1 1 := by simp [Graded]
  simpa only [pow_succ,← mul_assoc,mul_one] using h.mul he

theorem Graded.lower (h : Graded (p * X^i) n a) (hm : m ≤ i) :
    Graded (p * X^m) (n+1) 0 := by
  by_cases hp : p = 0
  · rw [hp,zero_mul];exact graded_zero _
  have he := h.1
  rw [natDegree_mul hp (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at he
  have hh : (p * X^m).natDegree < n+1 := by
    rw [natDegree_mul hp (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    omega
  exact ⟨hh.le,coeff_eq_zero_of_natDegree_lt hh⟩

end InfinityChart

end Septic.HasseWitt

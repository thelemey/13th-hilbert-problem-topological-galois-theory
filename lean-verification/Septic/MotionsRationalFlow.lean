import Septic.MotionsLinear
import Septic.MotionsValues

/-! Записка 61. §8. Рациональная линеаризация, формула по коэффициентам и делимость, включая полюсы. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}

noncomputable def rationalFlow (k : Type) [Field k] [Algebra k M] (n : ℕ) (f P Q : M[X]) :
    Derivation k M M →ₗ[M] M[X] where
  toFun D := linearFlow k n f P D * Q - P * linearFlow k n f Q D
  map_add' D E := by simp only [map_add];ring
  map_smul' c D := by simp only [map_smul,RingHom.id_apply,smul_eq_C_mul];ring

theorem rational_apply (D : Derivation k M M) (n : ℕ) (f P Q : M[X]) :
    rationalFlow k n f P Q D = flow D n f P * Q - P * flow D n f Q := rfl

theorem rational_formula (D : Derivation k M M) (n : ℕ) (f P Q : M[X]) :
    rationalFlow k n f P Q D = critical n f * (diff D P * Q - P * diff D Q) -
      X * diff D f * (derivative P * Q - P * derivative Q) := by
  rw [rational_apply,flow_apply,flow_apply]
  ring

theorem fixed_fraction (D : Derivation k M M) {a b : M} (h : D (a/b) = 0) :
    b * D a - a * D b = 0 := by
  by_cases hb : b = 0
  · rw [hb,map_zero,zero_mul,mul_zero,sub_zero]
  rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero hb))

theorem Family.rational_divides (h : Family k n m f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0)
    (hd : ∀ i, D (values x P i / values x Q i) = 0) :
    f ∣ rationalFlow k n f P Q D := by
  apply h.vanishing hi hx
  intro i
  rw [rational_apply,eval_sub,eval_mul,eval_mul,flow_value D n (hx i),flow_value D n (hx i)]
  have he := fixed_fraction D (hd i)
  unfold values at he
  linear_combination x i * eval (x i) (derivative f) * he

theorem Family.rational_bound [CharZero M] (h : Family k n m f) (D : Derivation k M M)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    (rationalFlow k n f P Q D).natDegree ≤ m+2*d := by
  rw [rational_apply]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_mul_le_of_le (h.flow_bound D P) hq).trans (by omega)
  exact (natDegree_mul_le_of_le hp (h.flow_bound D Q)).trans (by omega)

end Septic.Motions

import Septic.MotionsFamily
import Septic.MotionsJoint
import Mathlib.Algebra.Polynomial.Reverse

/-! Записка 61. §4. Восстановление z по F=f/zⁿ и любой непостоянной полиномиальной подстановке. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}

open IntermediateField
open scoped IntermediateField
variable {Ω : Type} [Field Ω] [Algebra M Ω] {z : Ω}

theorem reversed_input (hz : z ≠ 0) (f : M[X]) :
    aeval z⁻¹ f.reverse = aeval z f / z^f.natDegree := by
  letI : Invertible z := invertibleOfNonzero hz
  apply (eq_div_iff (pow_ne_zero _ hz)).mpr
  rw [aeval_def,aeval_def,← invOf_eq_inv]
  exact eval₂_reverse_mul_pow _ z f

theorem Family.reverse_top (h : Family k n m f) : f.reverse.coeff n = 1 := by
  rw [coeff_reverse,h.degree,revAt_le le_rfl,Nat.sub_self,h.base]

theorem Family.reverse_next (h : Family k n m f) : f.reverse.coeff (n-1) ≠ 0 := by
  have hn := h.pos.trans h.lt
  rw [coeff_reverse,h.degree,revAt_le (Nat.sub_le _ _),show n-(n-1) = 1 by omega]
  exact h.nonzero Nat.one_pos h.pos

theorem Family.joint [CharZero Ω] [IsAlgClosed Ω] (h : Family k n m f)
    (ht : Transcendental M z) (hp : 0 < P.natDegree) :
    z ∈ M⟮aeval z f / z^n,aeval z P⟯ := by
  have hn := h.pos.trans h.lt
  have hf : 0 < f.reverse.natDegree :=
    hn.trans_le (le_natDegree_of_ne_zero (by rw [h.reverse_top];exact one_ne_zero))
  have hz : z ≠ 0 := fun he => ht (he.symm ▸ isAlgebraic_zero)
  have he : f.reverse.coeff (n-1+1) ≠ 0 := by
    rw [Nat.sub_add_cancel hn,h.reverse_top];exact one_ne_zero
  have ht' : Transcendental M z⁻¹ := fun ha => ht (by simpa using ha.inv)
  have hi := pole_joint ht' hf hp h.reverse_next he
  rw [inv_inv,reversed_input hz,h.degree] at hi
  simpa only [inv_inv] using inv_mem hi

end Septic.Motions

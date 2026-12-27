import Septic.FiniteConstants
import Mathlib.FieldTheory.KummerPolynomial

/-! Записка 43, леммы 3–4. Различные квадратные классы дают
ортогональные радикалы относительно билинейной формы следа. -/
namespace Septic
open Module Polynomial Finset

variable {F M ι : Type} [Field F] [Field M] [Algebra F M] [FiniteDimensional F M]

theorem radical_trace {x : M} {a : F} (h : x*x = algebraMap F M a)
    (hn : ¬ IsSquare a) : Algebra.trace F M x = 0 := by
  have he : X ^ 2 - C a = minpoly F x := by
    refine minpoly.eq_of_irreducible_of_monic
      (X_pow_sub_C_irreducible_of_prime Nat.prime_two ?_) ?_ (monic_X_pow_sub_C a (by decide))
    · intro b hb
      exact hn ⟨b,by rw [← hb,pow_two]⟩
    · rw [map_sub,map_pow,aeval_X,aeval_C,pow_two,h,sub_self]
  rw [trace_eq_finrank_mul_minpoly_nextCoeff,← he]
  simp [nextCoeff,coeff_X_pow]

theorem radical_independent [CharZero F] {x : ι → M} {a : ι → F}
    (h : ∀ i, x i * x i = algebraMap F M (a i)) (hn : ∀ i, a i ≠ 0)
    (hd : ∀ i j, i ≠ j → ¬ IsSquare (a i * a j)) : LinearIndependent F x := by
  rw [linearIndependent_iff']
  intro s g he i hi
  have ht (j : ι) (hj : j ≠ i) : Algebra.trace F M (x j * x i) = 0 := by
    apply radical_trace _ (hd j i hj)
    rw [mul_mul_mul_comm,h,h,map_mul]
  have ha := congrArg (fun z => Algebra.trace F M (z * x i)) he
  dsimp only at ha
  rw [sum_mul,map_sum,zero_mul,map_zero,sum_eq_single_of_mem i hi] at ha
  · rw [smul_mul_assoc,map_smul,h,Algebra.trace_algebraMap,nsmul_eq_mul,smul_eq_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_right (mul_ne_zero
      (Nat.cast_ne_zero.mpr finrank_pos.ne') (hn i))
  · intro j _ hj
    rw [smul_mul_assoc,map_smul,ht j hj,smul_zero]

end Septic

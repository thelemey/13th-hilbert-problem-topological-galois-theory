import Septic.MotionsFamily

/-! Записка 61. §3. Производная первой рациональной функции по аргументу и разложение R по параметрам. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}

theorem first_derivative (f : M[X]) (hn : 0 < n) (hz : z ≠ 0)
    (d : Derivation M Ω Ω) (hd : d z = 1) :
    d (aeval z f / z^n) = aeval z (critical n f) / z^(n+1) := by
  let t := aeval z f / z^n
  have he : t*z^n = aeval z f := div_mul_cancel₀ _ (pow_ne_zero n hz)
  have hh := congrArg d he
  rw [d.leibniz,d.leibniz_pow,d.map_aeval,nsmul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,hd,mul_one,mul_one] at hh
  have hu : z^n = z^(n-1)*z := by rw [← pow_succ,Nat.sub_add_cancel hn]
  change d t = _
  rw [eq_div_iff (pow_ne_zero _ hz),critical,map_sub,map_mul,map_mul,aeval_X,aeval_C,
    map_natCast,← he,pow_succ,hu]
  rw [hu] at hh
  linear_combination z*hh

theorem Family.critical_expansion (h : Family k n m f) :
    critical n f = C (-(n:M)) + ∑ j : Fin m,
      C (((j.val+1:ℕ):M)-n) * C (parameters f m j) * X^(j.val+1) := by
  ext i
  rw [critical_coeff,coeff_add,coeff_C,finset_sum_coeff]
  simp only [← map_mul,coeff_C_mul_X_pow]
  cases i with
  | zero =>
    simp [h.base]
  | succ i =>
    by_cases hi : i < m
    · rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin m)]
      · simp [parameters]
      · intro j _ hj
        have hne : i ≠ j.val := fun e => hj (Fin.ext e.symm)
        simp [hne]
      simp
    rw [h.top (i+1) (by omega),Finset.sum_eq_zero]
    · split <;> simp_all
    intro j _
    have hne : i ≠ j.val := by omega
    simp [hne]

end Septic.Motions

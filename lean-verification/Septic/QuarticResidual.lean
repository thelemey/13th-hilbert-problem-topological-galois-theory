import Septic.MotionsPartials

/-! Записка 62, §2. Класс f по модулю R не является скаляром
даже над полем определения подстановки. Достаточно двух
независимых дифференцирований по параметрам c и b. -/
namespace Septic.QuarticMotion
open Polynomial Motions
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {f U P T : M[X]} {t : M}

theorem residual_nonscalar (hf : Family k 7 3 f) (s : M) :
    ¬ critical 7 f ∣ f - C s := by
  rintro ⟨Q,hQ⟩
  obtain ⟨d,_,hd⟩ := hf.ordered_partials
  let δ := d 2
  let ε := d 1
  have hc : diff δ f = X := by
    change diff (d 2) f = _
    rw [hd]; exact pow_one _
  have hb : diff ε f = X^2 := hd 1
  have h₁ := congrArg (diff δ) hQ
  have h₂ := congrArg (diff ε) hQ
  rw [map_sub,diff_C,Derivation.leibniz,critical_diff,hc,smul_eq_mul,smul_eq_mul] at h₁
  rw [map_sub,diff_C,Derivation.leibniz,critical_diff,hb,smul_eq_mul,smul_eq_mul] at h₂
  have hnum (n : ℕ) [n.AtLeastTwo] :
      C (OfNat.ofNat n : M) = (OfNat.ofNat n : M[X]) := map_ofNat C _
  have hX : critical 7 (X : M[X]) = -6 * X := by
    norm_num [critical]
    rw [hnum 7]
    ring
  have hX₂ : critical 7 (X^2 : M[X]) = -5 * X^2 := by
    norm_num [critical,derivative_pow]
    rw [hnum 2,hnum 7]
    ring
  rw [hX] at h₁
  rw [hX₂] at h₂
  let A : M[X] := X^2 + C (5 * δ s) * X - C (6 * ε s)
  have ha : critical 7 f ∣ A := by
    refine ⟨6 * diff ε Q - 5 * X * diff δ Q,?_⟩
    unfold A
    rw [map_mul,map_mul,map_ofNat,map_ofNat]
    linear_combination 6 * h₂ - 5 * X * h₁
  have hdA : A.natDegree = 2 := by
    unfold A
    compute_degree!
  have hn : A ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hdA
    contradiction
  have h := natDegree_le_of_dvd ha hn
  rw [hf.critical_degree,hdA] at h
  omega

theorem rhs_nonscalar (hf : Family k 7 3 f) (ht : t ≠ 0)
    (hr : critical 7 f ∣ U + C t * f) (s : M) :
    ¬ critical 7 f ∣ U - C s := by
  intro hu
  obtain ⟨Q,hQ⟩ := dvd_sub hr hu
  apply residual_nonscalar hf (-s/t)
  refine ⟨C t⁻¹ * Q,?_⟩
  rw [div_eq_mul_inv,map_mul,map_neg]
  have hi : C t * C t⁻¹ = (1 : M[X]) := by rw [← map_mul,mul_inv_cancel₀ ht,map_one]
  linear_combination C t⁻¹ * hQ - f * hi

theorem bare_inverse_impossible (hf : Family k 7 3 f) (ht : t ≠ 0)
    (hr : critical 7 f ∣ X * T * derivative P + C t * f)
    (hi : critical 7 f ∣ X * U * derivative P - 1) (s : M) :
    ¬ critical 7 f ∣ T - C s * U := by
  rintro ⟨Q,hQ⟩
  obtain ⟨A,hA⟩ := hi
  apply rhs_nonscalar hf ht hr s
  refine ⟨X * Q * derivative P + C s * A,?_⟩
  linear_combination X * derivative P * hQ + C s * hA

end Septic.QuarticMotion

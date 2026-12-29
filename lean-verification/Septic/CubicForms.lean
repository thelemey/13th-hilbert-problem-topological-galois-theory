import Septic.CubicBounds

/-! Записка 49, §6. Однородная подстановка D/N в многочлен
степени не выше n. При весах D ≤ 2 и N ≤ 3 все слагаемые после
первого имеют вес не выше 3n−1. -/
namespace Septic.Cubic
open Polynomial WeierstrassCurve Affine
noncomputable section
variable {M R : Type} [Field M] [CommRing R] {W : WeierstrassCurve M}

def form (φ : M →+* R) (n : ℕ) (p : M[X]) (D N : R) :=
  ∑ i ∈ Finset.range (n+1), φ (p.coeff i) * D^i * N^(n-i)

theorem form_value {p : M[X]} {n : ℕ} (hp : p.natDegree ≤ n) (x v : M) :
    form (RingHom.id M) n p (x*v) v = p.eval x * v^n := by
  rw [form,eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [RingHom.id_apply,mul_pow,← mul_assoc,mul_assoc _ (v^i),← pow_add,Nat.add_sub_of_le hn]

theorem form_map {S : Type} [CommRing S] (ψ : R →+* S) (φ : M →+* R)
    (n : ℕ) (p : M[X]) (D N : R) :
    ψ (form φ n p D N) = form (ψ.comp φ) n p (ψ D) (ψ N) := by
  simp [form,map_sum]

theorem form_mem {I : Ideal R} {D N : R} (hD : D ∈ I) (hN : N ∈ I)
    (φ : M →+* R) (n : ℕ) (p : M[X]) : form φ n p D N ∈ I^n := by
  refine Ideal.sum_mem _ fun i hi => ?_
  have hn := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_assoc]
  apply Ideal.mul_mem_left
  have he := Ideal.mul_mem_mul (Ideal.pow_mem_pow hD i) (Ideal.pow_mem_pow hN (n-i))
  rwa [← pow_add,Nat.add_sub_of_le hn] at he

theorem weight_sum {ι : Type} (s : Finset ι) (f : ι → W.toAffine.CoordinateRing)
    (d : ℕ) (h : ∀ i ∈ s, weight (f i) ≤ d) : weight (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,weight,(Algebra.norm_eq_zero_iff_of_basis
      (CoordinateRing.basis W.toAffine)).mpr rfl,natDegree_zero]
    exact Nat.zero_le _
  | @insert i t hn ih =>
    rw [Finset.sum_insert hn]
    exact (weight_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).trans (max_self d).le

theorem form_bound {D N : W.toAffine.CoordinateRing} (hD : weight D ≤ 2) (hN : weight N ≤ 3)
    (n : ℕ) (p : M[X]) : weight (form (scalar W) n p D N) ≤ 3*n := by
  apply weight_sum
  intro i hi
  have hn := Finset.mem_range.mp hi
  exact (weight_product (weight_scale _ (weight_power hD i)) (weight_power hN (n-i))).trans
    (by omega)

theorem form_tail {D N : W.toAffine.CoordinateRing} (hD : weight D ≤ 2) (hN : weight N ≤ 3)
    (n : ℕ) (p : M[X]) :
    weight (form (scalar W) n p D N - scalar W (p.eval 0)*N^n) ≤ 3*n-1 := by
  rw [form,Finset.sum_range_succ',pow_zero,mul_one,Nat.sub_zero,coeff_zero_eq_eval_zero,add_sub_cancel_right]
  apply weight_sum
  intro i hi
  have hn := Finset.mem_range.mp hi
  exact (weight_product (weight_scale _ (weight_power hD (i+1)))
    (weight_power hN (n-(i+1)))).trans (by omega)

end
end Septic.Cubic

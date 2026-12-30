import Septic.QuarticMotionFour

/-! Записка 62. §4. Различие между простым корнем предельной подстановки и кратным корнем септики. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}

variable {i j : Label}

theorem factor_simple (x : Label → M) (i : Label) : eval (x i) (derivative (factor x)) ≠ 0 := by
  have he : x i ∈ univ.image x := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  rw [factor,← mul_prod_erase _ _ he,derivative_mul,derivative_sub,derivative_X,derivative_C,
    sub_zero,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro t ht
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (mem_erase.mp ht).1.symm

theorem repeated_zero (hij : i ≠ j) (he : x i = x j) :
    eval (x i) (sevenPolynomial x) = 0 ∧ eval (x i) (derivative (sevenPolynomial x)) = 0 := by
  have hh : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have heq : eval (x i) (∏ l ∈ univ.erase i, (X - C (x l))) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero hh (by rw [eval_sub,eval_X,eval_C,he,sub_self])
  rw [sevenPolynomial,pointsPolynomial,← mul_prod_erase _ _ (mem_univ i)]
  simp [derivative_mul,heq]

theorem constant_forces_simple (h : ∀ l, eval (x l) P = w)
    (hc : (univ.image x).card = 4) (hd : P.natDegree ≤ 4) (hn : 0 < P.natDegree)
    (i : Label) : eval (x i) (derivative P) ≠ 0 := by
  have ht := bound_card h hn
  rw [hc] at ht
  have he : P.natDegree = 4 := hd.antisymm ht
  let c := P.coeff 4
  have hu : c ≠ 0 := by
    unfold c
    rw [← he,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn)
  have heq := polynomial_unique (P:=C c⁻¹ * P) (w:=c⁻¹*w) (x:=x)
    (fun l => by rw [eval_mul,eval_C,h]) hc ((natDegree_C_mul_le _ _).trans hd)
    (by rw [coeff_C_mul];exact inv_mul_cancel₀ hu)
  intro hz
  apply factor_simple x i
  rw [← heq,derivative_sub,derivative_C,sub_zero,derivative_C_mul,eval_mul,hz,mul_zero]

end Septic.QuarticMotion

import Septic.NinetyParameter

/-! Записка 52. Степень, старший коэффициент, производная и простота корней над обычными значениями. -/
namespace Septic.Ninety
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {l t x y s : F}

noncomputable def poly (l s : F) : F[X] := X^4*(X-1)^2*(X-C l)-C s

theorem leading_degree (l : F) :
    (X^4*(X-C 1)^2*(X-C l) : F[X]).natDegree = 7 := by
  have ha := (monic_X (R:=F)).pow 4
  have hb := (monic_X_sub_C (1:F)).pow 2
  rw [natDegree_mul (ha.mul hb).ne_zero (monic_X_sub_C l).ne_zero,
    natDegree_mul ha.ne_zero hb.ne_zero,natDegree_X_pow,natDegree_pow,natDegree_X_sub_C,
    natDegree_X_sub_C]

theorem poly_monic (l s : F) : (poly l s).Monic := by
  have hm := (((monic_X (R:=F)).pow 4).mul ((monic_X_sub_C 1).pow 2)).mul (monic_X_sub_C l)
  unfold poly
  rw [show (X-1:F[X]) = X-C 1 by rw [map_one]]
  apply hm.sub_of_left
  refine degree_C_le.trans_lt ?_
  rw [degree_eq_natDegree hm.ne_zero,leading_degree]
  norm_num

theorem poly_degree (l s : F) : (poly l s).natDegree = 7 := by
  unfold poly
  rw [natDegree_sub_C,show (X-1:F[X]) = X-C 1 by rw [map_one],leading_degree]

theorem eval_poly (l s t : F) : (poly l s).eval t = f l t-s := by simp [poly,f]

theorem eval_derivative (l s t : F) : (derivative (poly l s)).eval t = velocity l t := by
  simp [poly,velocity,q,derivative_mul,derivative_pow]
  ring

theorem map_poly {M : Type} [Field M] (j : F →+* M) (l s : F) :
    (poly l s).map j = poly (j l) (j s) := by simp [poly]

theorem map_f {M : Type} [Field M] (j : F →+* M) (l t : F) : j (f l t) = f (j l) (j t) := by
  simp [f]

theorem simple [CharZero F] (h : Parameter l) (hs : s ≠ 0) (hv : s ≠ branch l)
    (ht : f l t = s) : (derivative (poly l s)).eval t ≠ 0 := by
  rw [eval_derivative]
  intro hu
  exact (h.critical hu).elim (fun he => hs (ht.symm.trans he)) (fun he => hv (ht.symm.trans he))

end Septic.Ninety

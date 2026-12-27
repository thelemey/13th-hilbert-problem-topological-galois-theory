import Septic.RationalImages
import Septic.PencilExtension

/-! Записка 41, §12. Умножение двух дробей на знаменатели.
Ненулевой столбец знаменателя позволяет исключить нулевую матрицу. -/
namespace Septic
open Polynomial

variable {E M : Type} [Field E] [Field M] [Algebra E M]

def differenceMatrix (P Q R S : E[X]) : Mat3 E := Matrix.of fun i j =>
  P.coeff i.val * S.coeff j.val - Q.coeff i.val * R.coeff j.val

theorem difference_det (P Q R S : E[X]) : (differenceMatrix P Q R S).det = 0 := by
  simp only [Matrix.det_fin_three,differenceMatrix,Matrix.of_apply]
  ring

theorem difference_ne {P Q R S : E[X]} (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2)
    (hs : S.natDegree ≤ 2) (hn : S ≠ 0) (hd : ∀ a : E, P ≠ C a * Q) :
    differenceMatrix P Q R S ≠ 0 := by
  intro he
  let j : Fin 3 := ⟨S.natDegree, by omega⟩
  have hj : S.coeff j.val ≠ 0 := leadingCoeff_ne_zero.mpr hn
  apply hd (R.coeff j.val / S.coeff j.val)
  ext n
  rw [coeff_C_mul]
  by_cases h : n < 3
  · have hh := congrArg (fun U : Mat3 E => U ⟨n,h⟩ j) he
    change P.coeff n * S.coeff j.val - Q.coeff n * R.coeff j.val = 0 at hh
    rw [div_mul_eq_mul_div,eq_div_iff hj,mul_comm (R.coeff j.val)]
    exact sub_eq_zero.mp hh
  · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < n by omega),
        coeff_eq_zero_of_natDegree_lt (show Q.natDegree < n by omega),mul_zero]

theorem difference_eval {P Q R S : E[X]} (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2)
    (hr : R.natDegree ≤ 2) (hs : S.natDegree ≤ 2) (x y : M) :
    relationMap E x y (differenceMatrix P Q R S) =
      aeval x P * aeval y S - aeval x Q * aeval y R := by
  have he (A : E[X]) (ha : A.natDegree ≤ 2) (z : M) :
      aeval z A = ∑ i : Fin 3, A.coeff i.val • z ^ i.val := by
    rw [aeval_eq_sum_range' (show A.natDegree < 3 by omega),← Fin.sum_univ_eq_sum_range]
  change (∑ i, ∑ j, differenceMatrix P Q R S i j • (x^i.val * y^j.val)) = _
  rw [he P hp,he S hs,he Q hq,he R hr]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,
    differenceMatrix,Matrix.of_apply,Algebra.smul_def,map_sub,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem singular_of_images {x y z : M} (h : RationalImage E x z) (h' : RationalImage E y z) :
    SingularRelation E x y := by
  obtain ⟨P,Q,hp,hq,h₁,h₂,rfl⟩ := h
  obtain ⟨R,S,hr,hs,_,h₃,he⟩ := h'
  refine ⟨_,difference_ne hp hq hs (fun hz => h₃ (by rw [hz,map_zero])) h₁,
    difference_det P Q R S,?_⟩
  rw [difference_eval hp hq hr hs]
  rw [mul_comm (aeval x Q)]
  exact sub_eq_zero.mpr ((div_eq_div_iff h₂ h₃).mp he)

end Septic

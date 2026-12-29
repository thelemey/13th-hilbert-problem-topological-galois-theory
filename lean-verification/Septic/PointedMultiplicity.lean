import Septic.PointedValues
import Septic.CubicSeparation

/-! Записка 49, §6. Функция на кубике имеет нуль кратности не менее
четырёх в −Qₓ. В самой точке Qₓ она отлична от нуля, если Qₓ
не совпадает со своей противоположной и L(0) ≠ 0. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve Affine Cubic Polynomial
open scoped Classical
noncomputable section
variable {M : Type} [Field M] {Q : Quartic M} {q : M}

def sectionFunction (Q : Quartic M) (q : M) (P L : M[X]) :=
  cleared (scalar (pointed Q)) (2*q) P L (denX Q) (numX Q q) (numV Q q)

theorem section_weight (hq : q^2 = Q 0) {P L : M[X]} (ho : P.eval 0 + q*L.eval 0 = 0) :
    Cubic.weight (sectionFunction Q q P L) ≤ 11 := by
  refine cleared_bound (den_bound Q) (num_bound Q q) (numV_bound hq) ?_
  rw [← hq]
  linear_combination 2*q*ho

theorem numV_mem {I : Ideal (pointed Q).toAffine.CoordinateRing}
    (hd : denX Q ∈ I) (hn : numX Q q ∈ I) : numV Q q ∈ I^2 := by
  refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hd 2)) ?_)
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hn 2))
  rw [sq]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hd) hn

variable [CharZero M] [(pointed Q).IsElliptic]

theorem section_fourfold (hq : q^2 = Q 0) (hn : q ≠ 0) (P L : M[X]) :
    sectionFunction Q q P L ∈ atPoint (-(mate hq hn))^4 := by
  have hd : denX Q ∈ atPoint (-(mate hq hn)) := by
    rw [mate,Point.neg_some,← value_zero,den_value,sub_self,mul_zero]
  have hv : numX Q q ∈ atPoint (-(mate hq hn)) := by
    rw [mate,Point.neg_some,← value_zero,num_value]
    have he := (mate_graph Q hq hn).snd
    simp only [negY,toAffine,pointed]
    linear_combination he
  exact cleared_mem hd hv (numV_mem hd hv) _ _ _ _

theorem section_ne (hq : q^2 = Q 0) (hn : q ≠ 0) (hm : (4:ℕ) • mate hq hn ≠ 0)
    {P L : M[X]} (hp : P.natDegree ≤ 4) (hl : L.natDegree ≤ 2)
    (ho : P.eval 0 + q*L.eval 0 = 0) (hL : L.eval 0 ≠ 0) :
    sectionFunction Q q P L ≠ 0 := by
  have hs := (equation_iff_nonsingular (W := pointed Q)).mp (mate_point hq hn)
  have he : value hs (denX Q) = 0*value hs (numX Q q) := by
    rw [den_value,sub_self,mul_zero,zero_mul]
  have hv : value hs (numX Q q) ≠ 0 := by
    intro hz
    rw [num_value] at hz
    have hh : mateY Q q = (pointed Q).toAffine.negY (mateX Q) (mateY Q q) := by
      apply mul_left_cancel₀ (mul_ne_zero (show (2:M) ≠ 0 by norm_num) hn)
      simp only [negY,toAffine,pointed]
      linear_combination hz - (mate_graph Q hq hn).snd
    apply hm
    change (4:ℕ) • Point.some hs = 0
    rw [show (4:ℕ) = 2*2 by decide,mul_smul,two_smul,two_smul,Point.add_self_of_Y_eq hh,zero_add]
  have hr : P.eval 0 + -q*L.eval 0 ≠ 0 := by
    intro hh
    apply mul_ne_zero (mul_ne_zero (show (2:M) ≠ 0 by norm_num) hn) hL
    linear_combination ho - hh
  intro hz
  have hh := (mate_graph Q hq hn).cleared_value hs he hp hl
  unfold sectionFunction at hz
  rw [hz,map_zero] at hh
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn) hr) (pow_ne_zero _ hv) hh.symm

end
end Septic.Diagram.Pointed

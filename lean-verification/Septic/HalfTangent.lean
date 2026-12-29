import Septic.DifferenceTest
import Mathlib.Tactic.ComputeDegree

/-! Записка 49, §6. Касательная через фиксированный центр проекции
на кубике с a₁=a₃=0. Абсцисса точки касания удовлетворяет уравнению
степени четыре, знак ординаты выбирается по центру. -/
namespace Septic.Cubic
open WeierstrassCurve Affine Polynomial Quarter
open scoped Classical
variable {M : Type} [Field M] {W : WeierstrassCurve M} {d s e h l x y : M}
noncomputable section

def cubicRhs (W : WeierstrassCurve M) (x : M) := x^3+W.a₂*x^2+W.a₄*x+W.a₆

def gradient (W : WeierstrassCurve M) (x : M) := 3*x^2+2*W.a₂*x+W.a₄

def halves (W : WeierstrassCurve M) (d : M) : M[X] :=
  X^4-C (4*d)*X^3-C (2*W.a₄+4*d*W.a₂)*X^2-C (8*W.a₆+4*d*W.a₄)*X+
    C (W.a₄^2-4*(W.a₂+d)*W.a₆)

theorem degree_halves (W : WeierstrassCurve M) (d : M) : (halves W d).natDegree = 4 := by
  unfold halves
  compute_degree!

theorem eval_halves (W : WeierstrassCurve M) (d e : M) :
    (halves W d).eval e = gradient W e ^ 2 - 4*cubicRhs W e*(d+W.a₂+2*e) := by
  simp only [halves,gradient,cubicRhs,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
  ring

structure Tangent (W : WeierstrassCurve M) (d s e h l : M) : Prop where
  onCurve : h^2 = cubicRhs W e
  nonzero : h ≠ 0
  deriv : 2*h*l = gradient W e
  first : l^2 = d+W.a₂+2*e
  second : s = h+l*(d-e)

theorem tangent_factor (he : h^2 = cubicRhs W e) (hl : 2*h*l = gradient W e)
    (hd : l^2 = d+W.a₂+2*e) (x : M) :
    cubicRhs W x - (h+l*(x-e))^2 = (x-e)^2*(x-d) := by
  unfold cubicRhs at he ⊢
  unfold gradient at hl
  linear_combination -he - (x-e)*hl - (x-e)^2*hd

theorem on_iff (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    W.toAffine.Equation x y ↔ y^2 = cubicRhs W x := by
  simp [equation_iff,toAffine,h₁,h₃,cubicRhs]

theorem tangent_exists [CharZero M] [IsAlgClosed M] [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (hs : s^2 = cubicRhs W d) :
    ∃ e h l, (halves W d).eval e = 0 ∧ Tangent W d s e h l := by
  obtain ⟨e,he⟩ := IsAlgClosed.exists_root (halves W d) (by
    intro hz; have hu := degree_halves W d
    rw [natDegree_eq_of_degree_eq_some hz] at hu; contradiction)
  obtain ⟨h,hh⟩ := IsAlgClosed.exists_pow_nat_eq (cubicRhs W e) (n := 2) (by decide)
  refine ⟨e,?_⟩
  have hp := (equation_iff_nonsingular (W := W)).mp ((on_iff h₁ h₃).mpr hh)
  have hr : (halves W d).eval e = 0 := he
  rw [eval_halves,← hh] at hr
  have hn : h ≠ 0 := by
    intro hz
    rw [hz] at hr
    have hu : gradient W e = 0 := by simpa using hr
    rcases ((nonsingular_iff _ _).mp hp).2 with ha | ha
    · exact ha (by rw [hz,mul_zero]; exact hu.symm)
    · exact ha (by simp [hz,toAffine,h₁,h₃])
  let l := gradient W e/(2*h)
  have hl : 2*h*l = gradient W e := mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hn)
  have hd : l^2 = d+W.a₂+2*e := by
    rw [← hl] at hr
    apply mul_left_cancel₀ (mul_ne_zero (show (4:M) ≠ 0 by norm_num) (pow_ne_zero 2 hn))
    linear_combination hr
  have ht := tangent_factor hh hl hd d
  rw [← hs,sub_self,mul_zero,sub_eq_zero] at ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hv | hv
  · exact ⟨h,l,he,hh,hn,hl,hd,hv⟩
  · exact ⟨-h,-l,he,by simpa using hh,neg_ne_zero.mpr hn,by linear_combination hl,
      by simpa using hd,by linear_combination hv⟩

end
end Septic.Cubic

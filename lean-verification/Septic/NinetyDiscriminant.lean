import Septic.SevenDiscriminant
import Septic.NinetyBranch
import Septic.SignedAction

/-! Записка 52. Явный дискриминант и чётность перестановок корней. -/
namespace Septic.Ninety
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {l t x y s : F}
variable {z : Label → F} {a b : F}

theorem difference_eval (he : sevenPolynomial z = poly l s) (t : F) :
    ∏ i, (z i-t) = s-f l t := by
  have hh := congrArg (eval t) he
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,eval_poly] at hh
  have hu : ∏ i, (z i-t) = ∏ i, (-(t-z i)) :=
    prod_congr rfl fun _ _ => (neg_sub _ _).symm
  rw [hu,prod_neg,hh]
  norm_num [Label]

variable [CharZero F]

theorem discriminant (h : Parameter l) (p : BranchPair l a b)
    (he : sevenPolynomial z = poly l s) :
    delta z ^ 2 = -(7:F)^7 * (s^2*(s-branch l))^2 := by
  have hh := derivative_product z
  have ha := h.common ((p.roots _).mpr (.inl rfl))
  have hb := h.common ((p.roots _).mpr (.inr rfl))
  have hz : ∏ i, z i = s := by simpa [f] using difference_eval he 0
  have ho : ∏ i, (z i-1) = s := by simpa [f] using difference_eval he 1
  simp only [he,eval_derivative,velocity,p.fact,prod_mul_distrib,prod_pow,prod_const,
    card_univ,show Fintype.card Label = 7 from rfl,hz,ho,difference_eval he,ha,hb] at hh
  linear_combination hh

omit [CharZero F] in
theorem Parameter.map {M : Type} [Field M] (h : Parameter l) (j : F →+* M) :
    Parameter (j l) := by
  simpa only [Parameter,map_mul,map_sub,map_ofNat,map_pow,map_zero] using congrArg j h

omit [CharZero F] in
theorem BranchPair.map {M : Type} [Field M] (p : BranchPair l a b) (j : F →+* M) :
    BranchPair (j l) (j a) (j b) := by
  have hu := p.fact 0
  have hv := p.fact 1
  have hx : 4*j l = 7*(0-j a)*(0-j b) := by
    simpa [q,map_ofNat] using congrArg j hu
  have hy : 7-(6*j l+5)+4*j l = 7*(1-j a)*(1-j b) := by
    simpa [q,map_ofNat] using congrArg j hv
  refine ⟨j.injective.ne p.diff,fun t => ?_⟩
  unfold q
  linear_combination (1-t)*hx+t*hy

end Septic.Ninety

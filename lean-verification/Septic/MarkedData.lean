import Septic.MarkedDeviation

/-! Записка 45, §5. Отмеченная точка, опорная метка и общий
коэффициент в поле вычетов. -/
namespace Septic
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {p q s j w a x : M} {u r J : Resid v.valuationSubring}

structure MarkedAt (v : Valuation M ℤᵐ⁰) (p q s j w a x : M)
    (u r J : Resid v.valuationSubring) : Prop where
  ne : p ≠ q
  scale : r ≠ 0
  anchor : J ≠ u
  left : Reduces v.valuationSubring p u
  right : Reduces v.valuationSubring q u
  unit : Reduces v.valuationSubring s (r^2)
  ref : Reduces v.valuationSubring j J
  root : Reduces v.valuationSubring w (r*(J-u))
  label : Reduces v.valuationSubring a u
  zero : Reduces v.valuationSubring x 0
  ref_sq : w^2 = s*((j-p)*(j-q))
  sq : x^2 = s*((a-p)*(a-q))

theorem reduces_midTerm {V : ValuationSubring M} {U A : Resid V}
    (hp : Reduces V p U) (hq : Reduces V q U) (ha : Reduces V a A) :
    Reduces V (midTerm p q a) (2*(A-U)) := by
  rw [show 2*(A-U) = 2*A-U-U by ring]
  exact (((Reduces.ofNat V 2).mul ha).sub hp).sub hq

theorem reduces_errorFactor {V : ValuationSubring M} {U R T B : Resid V}
    (hp : Reduces V p U) (hq : Reduces V q U) (hs : Reduces V s R)
    (hj : Reduces V j T) (ha : Reduces V a B) :
    Reduces V (errorFactor p q s j a) (errorFactor U U R T B) :=
  (hs.mul (ha.sub hj)).mul (((ha.add hj).sub hp).sub hq)

namespace MarkedAt

theorem flip (h : MarkedAt v p q s j w a x u r J) :
    MarkedAt v p q s j (-w) a x u (-r) J :=
  ⟨h.ne,neg_ne_zero.mpr h.scale,h.anchor,h.left,h.right,by rw [neg_sq];exact h.unit,
    h.ref,by rw [neg_mul];exact h.root.negative,h.label,h.zero,by rw [neg_sq];exact h.ref_sq,h.sq⟩

theorem factor_unit (h : MarkedAt v p q s j w a x u r J) :
    v (errorFactor p q s j a) = 1 := by
  apply (reduces_errorFactor h.left h.right h.unit h.ref h.label).val_eq
  rw [errorFactor,show u+J-u-u = J-u by ring]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.scale) (sub_ne_zero.mpr h.anchor.symm))
    (sub_ne_zero.mpr h.anchor)

theorem reduces_zero (h : MarkedAt v p q s j w a x u r J) :
    Reduces v.valuationSubring (deviation p q j w a x) 0 := by
  have he := ((reduces_midTerm h.left h.right h.ref).mul h.zero).sub
    (h.root.mul (reduces_midTerm h.left h.right h.label))
  simpa only [sub_self,mul_zero] using he

end MarkedAt
end Septic

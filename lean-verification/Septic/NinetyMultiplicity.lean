import Septic.NinetyPolynomial

/-! Записка 52. Индексы в конечных слоях, в том числе в общем критическом слое. -/
namespace Septic.Ninety
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] [CharZero F] {l t x y s : F}

omit [CharZero F] in
theorem root_iff : (poly l s).IsRoot t ↔ f l t = s := by
  rw [IsRoot,eval_poly,sub_eq_zero]

theorem multiplicity_one {P : F[X]} (h : P.IsRoot t) (hd : P.derivative.eval t ≠ 0) :
    P.rootMultiplicity t = 1 := by
  have hn : P ≠ 0 := fun he => hd (by rw [he,map_zero,eval_zero])
  have hh := (rootMultiplicity_pos hn).mpr h
  have hu := derivative_rootMultiplicity_of_root h
  rw [rootMultiplicity_eq_zero (show ¬ P.derivative.IsRoot t from hd)] at hu
  omega

omit [CharZero F] in
theorem second (l s : F) (ht : q l t = 0) :
    (derivative (derivative (poly l s))).eval t = t^3*(t-1)*(14*t-(6*l+5)) := by
  simp [poly,derivative_mul,derivative_pow]
  unfold q at ht
  linear_combination (4*t^3-3*t^2)*ht

theorem Parameter.double (h : Parameter l) (ht : q l t = 0) :
    (poly l (branch l)).rootMultiplicity t = 2 := by
  have hv := h.common ht
  have hn : t ≠ 0 := fun he => h.branch_ne (by rw [← hv,he];simp [f])
  have ho : t-1 ≠ 0 := fun he => h.branch_ne (by rw [← hv,sub_eq_zero.mp he];simp [f])
  have hd : 14*t-(6*l+5) ≠ 0 := by
    intro he
    apply h.disc_ne
    unfold q at ht
    linear_combination (14*t-(6*l+5))*he - 28*ht
  have he : (derivative (poly l (branch l))).IsRoot t := by
    rw [IsRoot,eval_derivative,velocity,ht,mul_zero]
  have hu := multiplicity_one he (by
    rw [second _ _ ht]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) ho) hd)
  rw [derivative_rootMultiplicity_of_root (root_iff.mpr hv)] at hu
  omega

theorem Parameter.index (h : Parameter l) (hs : f l t = s) (ht : s ≠ 0) :
    (poly l s).rootMultiplicity t = if q l t = 0 then 2 else 1 := by
  split_ifs with he
  · rw [← hs,h.common he]
    exact h.double he
  apply multiplicity_one (root_iff.mpr hs)
  rw [eval_derivative,velocity]
  have hn : t ≠ 0 := fun h' => ht (by rw [← hs,h'];simp [f])
  have ho : t-1 ≠ 0 := fun h' => ht (by rw [← hs,sub_eq_zero.mp h'];simp [f])
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) ho) he

end Septic.Ninety

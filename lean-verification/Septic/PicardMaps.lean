import Septic.DivisorMaps

/-! Записка 49, §7. Композиция прямого и обратного образов на Pic⁰ равна умножению на степень. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {S T : Finset (Valuation M ℤᵐ⁰)} {f : Valuation M ℤᵐ⁰ → ℤ}
    {K : Type} [Field K] [Algebra F K] [Algebra M K]
    {w : Valuation K ℤᵐ⁰}

namespace Cover
variable (c : Cover F M K)

theorem pull_principal : principal F M ≤ (principal F K).comap c.pullDiv := by
  rintro Z ⟨x,hx,he⟩
  refine ⟨algebraMap M K x,(map_ne_zero_iff _ (algebraMap M K).injective).mpr hx,?_⟩
  intro w hw
  obtain ⟨hv,ha⟩ := c.under w hw
  change c.pullAt Z w = _
  rw [pullAt,if_pos hw,ha.order hv hx,he _ hv]

noncomputable def pull : Pic0 F M →+ Pic0 F K :=
  QuotientAddGroup.map _ _ c.pullDiv c.pull_principal

theorem push_pull_div (Z : Div0 F M) :
    c.pushDiv (c.pullDiv Z) = finrank M K • Z := by
  apply Subtype.ext
  funext v
  change c.pushAt (c.pullDiv Z) v = finrank M K • Z.val v
  rw [pushAt,nsmul_eq_mul]
  split
  · exact c.pull_fiber Z ‹_›
  · rename_i h
    rw [not_ne_iff.mp (mt (valid Z) h),mul_zero]

variable [CharZero M] [CharZero K] [IsAlgClosed F] [FiniteDimensional M K]
    [IsScalarTower F M K] (hK : CurveField F K)
include hK in
theorem push_principal : principal F K ≤ (principal F M).comap c.pushDiv := by
  rintro Z ⟨y,hy,he⟩
  refine ⟨Algebra.norm M y,Algebra.norm_ne_zero_iff.mpr hy,?_⟩
  intro v hv
  change c.pushAt Z v = _
  rw [pushAt,if_pos hv,hK.order_norm hv (c.above v hv) (c.total v hv)]
  exact sum_congr rfl fun w hw => he w ((c.above v hv w).mp hw).1

noncomputable def push (hK : CurveField F K) : Pic0 F K →+ Pic0 F M :=
  QuotientAddGroup.map _ _ c.pushDiv (c.push_principal hK)

include hK in
theorem push_pull (Z : Pic0 F M) :
    c.push hK (c.pull Z) = finrank M K • Z := by
  refine QuotientAddGroup.induction_on Z ?_
  intro z
  change QuotientAddGroup.mk' (principal F M) (c.pushDiv (c.pullDiv z)) =
    finrank M K • QuotientAddGroup.mk' (principal F M) z
  rw [push_pull_div,map_nsmul]

end Cover

end Septic.Pic

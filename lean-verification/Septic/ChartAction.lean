import Septic.ClassAction
import Septic.PushFunctor
import Septic.AbelEquiv

/-! Записка 49, §7. Гомоморфизм группы классов, индуцированный непостоянной точкой. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}
variable {s t c d e f : F} {u r : Place F M}
variable [CharZero F] [CharZero M] [IsAlgClosed F]
    {K : Type} [Field K] [Algebra F K] [CharZero K] {j : M →ₐ[F] K}
open Filter

namespace Chart

noncomputable def toPoint (h : Chart p x y o) (c : Transfer j) :
    Pic0 F K →+ (model p).toAffine.Point :=
  h.abelEquiv.symm.toAddMonoidHom.comp c.push

omit [CharZero K] in
theorem toPoint_pair (h : Chart p x y o) (c : Transfer j) (a b : Place F K)
    {A B : (model p).toAffine.Point} (ha : h.place A = c.lower a)
    (hb : h.place B = c.lower b) :
    h.toPoint c (pairClass a b) = A-B := by
  change h.abelEquiv.symm (c.push (pairClass a b)) = _
  rw [c.pair,← ha,← hb,AddEquiv.symm_apply_eq,map_sub,abel_formula,abel_formula]
  exact eq_sub_iff_add_eq.mpr (pairClass_add _ _ _)

theorem represents (h : Chart p x y o) (hK : CurveField F K) (c : Transfer j) :
    Represents (Point.map j (Point.some h.point)) (h.toPoint c) := by
  choose R hr using fun w => h.place_onto (c.lower w)
  refine ⟨R,?_,fun a b => h.toPoint_pair c a b (hr a) (hr b)⟩
  have hn := (map_ne_zero_iff j j.injective).mpr h.xPole.1
  filter_upwards [eventual_unit hK hn] with w hw
  have he := hr w
  cases hh : R w with
  | zero =>
    rw [hh] at he
    change o = c.lower w at he
    have hu : (c.lower w).val x ≤ 1 := (c.lies w).reflect hw.le
    rw [← he] at hu
    have := order_nonneg _ hu
    rw [h.xPole.2.1] at this
    omega
  | @some a b ha =>
    rw [hh] at he
    have hu := h.at_some ha
    rw [he] at hu
    exact ⟨(c.value w a).mp (value_iff.mpr hu.fst),(c.value w b).mp (value_iff.mpr hu.snd)⟩

end Chart

end Septic.Pic

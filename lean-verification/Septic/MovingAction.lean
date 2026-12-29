import Septic.ChartAction

/-! Записка 49, §7. Каждая движущаяся точка короткой модели задаёт гомоморфизм группы классов и обратный образ. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}

theorem generic_coordinates {P : Points (model p) M} (hm : Moves F P)
    {r t : coordinates P} (hr : (r:M) = abscissa P) (ht : (t:M) = ordinate P)
    (hu : ((model p).baseChange (coordinates P)).toAffine.Nonsingular r t) :
    Point.map (coordinates P).val (Point.some hu) = P := by
  cases P with
  | zero =>
    obtain ⟨_,h,_⟩ := hm
    cases h
  | @some x y h =>
    have he : (coordinates (Point.some h)).val r = x := hr
    have he' : (coordinates (Point.some h)).val t = y := ht
    simp only [Point.map_some,he,he']

theorem moving_action [CharZero F] [CharZero M] [IsAlgClosed F]
    (h : CurveField F M) (hp : p ≠ 0) (hp' : p ≠ 1728)
    {P : Points (model p) M} (hm : Moves F P) :
    ∃ (f : Pic0 F M →+ (model p).toAffine.Point), Represents P f ∧
      ∃ (g : (model p).toAffine.Point →+ Pic0 F M) (d : ℕ), 0 < d ∧ ∀ z, f (g z) = d • z := by
  obtain ⟨r,t,hu,hr,ht⟩ := coordinates_model hp hp' hm
  obtain ⟨o,hc⟩ := hu.chart
  let c := transfer hu.quadratic.1 h (coordinates P).val
  have he := hc.represents h c
  have hrep := Eq.mp (congrArg (fun T => Represents T (hc.toPoint c))
    (generic_coordinates hm hr ht hc.point)) he
  refine ⟨_,hrep,c.pull.comp hc.abelEquiv.toAddMonoidHom,c.degree,c.positive,?_⟩
  intro z
  change hc.abelEquiv.symm (c.push (c.pull (hc.abelEquiv z))) = _
  rw [c.formula,map_nsmul,AddEquiv.symm_apply_apply]

end Septic.Pic

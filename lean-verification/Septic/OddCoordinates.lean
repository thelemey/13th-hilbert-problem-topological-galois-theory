import Septic.NaturalPointMaps

/-! Записка 49, §7. На общей точке естественность над полем
констант и аддитивность дают рациональность абсциссы образа
и отношения ординат по одной переменной. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    [CharZero M] {p q : F} {x y r s : M}

theorem Natural.coordinates (hd : Algebra.trdeg F M = 1) (hx : Transcendental F x)
    {f : Points (model p) M →+ Points (model q) M} (h : Natural f)
    {ha : ((model p).baseChange M).toAffine.Nonsingular x y}
    {hb : ((model q).baseChange M).toAffine.Nonsingular r s}
    (he : f (.some ha) = .some hb) :
    r ∈ F⟮x⟯ ∧ s/y ∈ F⟮x⟯ := by
  apply fixed_quotient hd hx
  intro σ hs
  have hh : axis (Point.map σ (Point.some ha)) = axis (Point.some ha) := by
    rw [Point.map_some]
    exact congrArg Option.some hs
  rcases (axis_fiber _ _).mp hh with ht|ht
  · have hu := h σ (Point.some ha)
    rw [ht,he,Point.map_some,Point.some.injEq] at hu
    rw [Point.map_some,Point.some.injEq] at ht
    exact Or.inl ⟨ht.2,hu.1.symm,hu.2.symm⟩
  · have hu := h σ (Point.some ha)
    rw [ht,map_neg,he,Point.neg_some,Point.map_some,Point.some.injEq] at hu
    rw [Point.map_some,Point.neg_some,Point.some.injEq] at ht
    refine Or.inr ⟨?_,hu.1.symm,?_⟩
    · simpa [model,short,baseChange,WeierstrassCurve.map,toAffine,negY] using ht.2
    · simpa [model,short,baseChange,WeierstrassCurve.map,toAffine,negY] using hu.2.symm

omit [CharZero M] [IsAlgClosed M] in
theorem moving_x (hd : Algebra.trdeg F M = 1) : ∃ t : M, Transcendental F t := by
  by_contra! h
  haveI : Algebra.IsAlgebraic F M := ⟨fun x => not_not.mp (h x)⟩
  exact one_ne_zero (hd.symm.trans (trdeg_eq_zero (R := F)))

end Septic.Deformation

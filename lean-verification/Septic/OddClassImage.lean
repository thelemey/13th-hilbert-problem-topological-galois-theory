import Septic.OddTrace

/-! Записка 49, §7. Устранение постоянной неоднозначности
в координатах нечётного представителя. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    [CharZero F] [CharZero M] {p q : F} {P : Points (model p) M} {x y r s : M}

omit [CharZero F] in
theorem odd_coordinates (hd : Algebra.trdeg F M = 1) (hx : Transcendental F x)
    {ha : ((model p).baseChange M).toAffine.Nonsingular x y}
    {hb : ((model q).baseChange M).toAffine.Nonsingular r s}
    (h : OverPoint (Point.some ha) (Point.some hb))
    (hn : ∀ σ : M →ₐ[F] M, Point.map σ (Point.some ha) = -Point.some ha →
      Point.map σ (Point.some hb) = -Point.some hb) :
    r ∈ F⟮x⟯ ∧ s/y ∈ F⟮x⟯ := by
  apply fixed_quotient hd hx
  intro σ hs
  have hh : axis (Point.map σ (Point.some ha)) = axis (Point.some ha) := by
    rw [Point.map_some]
    exact congrArg Option.some hs
  rcases (axis_fiber _ _).mp hh with ht|ht
  · have hu := (h σ ht).symm
    rw [Point.map_some,Point.some.injEq] at hu
    rw [Point.map_some,Point.some.injEq] at ht
    exact Or.inl ⟨ht.2,hu.1.symm,hu.2.symm⟩
  · have hu := (hn σ ht).symm
    rw [Point.neg_some,Point.map_some,Point.some.injEq] at hu
    rw [Point.map_some,Point.neg_some,Point.some.injEq] at ht
    refine Or.inr ⟨?_,hu.1.symm,?_⟩
    · simpa [model,short,baseChange,WeierstrassCurve.map,toAffine,negY] using ht.2
    · simpa [model,short,baseChange,WeierstrassCurve.map,toAffine,negY] using hu.2.symm

theorem ModMap.general_image (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728)
    (hq : q ≠ 0) (hq' : q ≠ 1728)
    {f : Points (model p) M →+ VariationSpace (model q) M} (h : ModMap f) (hn : f ≠ 0) :
    ∃ x y r s : M, Transcendental F x ∧ Transcendental F r ∧
      OnModel (algebraMap F M p) x y ∧ OnModel (algebraMap F M q) r s ∧
      r ∈ F⟮x⟯ ∧ s/y ∈ F⟮x⟯ := by
  obtain ⟨x,y,ha,hx,_⟩ := general_point hd hp hp'
  obtain ⟨T,hg,he,ho⟩ := h.odd_trace hd hf hq hq' (P := .some ha) ⟨x,rfl,hx⟩ hn
  cases T with
  | zero => exact (not_moves_zero _ _ hg).elim
  | @some r s hb =>
    obtain ⟨w,hw,ht⟩ := hg
    obtain rfl : r = w := Option.some.inj hw
    exact ⟨x,y,_,s,hx,ht,equation_model ha,equation_model hb,odd_coordinates hd hx he ho⟩

end Septic.Deformation

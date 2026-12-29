import Septic.OddCoordinates
import Septic.SeparateDifferentials

/-! Записка 49, §7. Ненулевой естественный гомоморфизм
обязан переводить общую точку в общую точку. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    [CharZero F] [CharZero M] {p q : F} {x y r s : M}

omit [CharZero F] [CharZero M] [IsAlgClosed M] in
theorem equation_model {p : F} (h : ((model p).baseChange M).toAffine.Nonsingular x y) :
    OnModel (algebraMap F M p) x y := by
  have he := (equation_iff ..).mp h.1
  simpa [model,short,baseChange,WeierstrassCurve.map,toAffine,map_ofNat,OnModel] using he

theorem general_point (hd : Algebra.trdeg F M = 1) (hp : p ≠ 0) (hp' : p ≠ 1728) :
    ∃ (x y : M) (h : ((model p).baseChange M).toAffine.Nonsingular x y),
      Transcendental F x ∧ Moves F (Point.some h + Point.some h) := by
  letI := model_elliptic hp hp'
  obtain ⟨x,hx⟩ := moving_x hd
  let u := algebraMap F M (p/(1728-p))
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+3*u*x+2*u) (n := 2) (by decide)
  have he : ((model p).baseChange M).toAffine.Nonsingular x y := by
    rw [← equation_iff_nonsingular,equation_iff]
    simpa [model,short,baseChange,WeierstrassCurve.map,toAffine,u,map_ofNat] using hy
  refine ⟨x,y,he,hx,?_⟩
  have h (W : WeierstrassCurve M) (hw : W = short u) (P : W.toAffine.Point)
      (hm : Moves F P) : Moves F (P + P) := by
    subst W
    exact double_moves (isAlgebraic_algebraMap _) P hm
  exact h ((model p).baseChange M) (by simp [short,model,baseChange,WeierstrassCurve.map,u,map_ofNat])
    (.some he) ⟨x,rfl,hx⟩

theorem Natural.general_image (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728)
    {f : Points (model p) M →+ Points (model q) M} (h : Natural f) (hn : f ≠ 0) :
    ∃ x y r s : M, Transcendental F x ∧ Transcendental F r ∧
      OnModel (algebraMap F M p) x y ∧ OnModel (algebraMap F M q) r s ∧
      r ∈ F⟮x⟯ ∧ s/y ∈ F⟮x⟯ := by
  obtain ⟨x,y,ha,hx,h2⟩ := general_point hd hp hp'
  have hg : Moves F (f (Point.some ha)) :=
    Classical.byContradiction fun hq => hn (h.kill hd hf ⟨x,rfl,hx⟩ h2 hq)
  cases he : f (Point.some ha) with
  | zero =>
    rw [he] at hg
    exact (not_moves_zero _ _ hg).elim
  | @some r s hb =>
    rw [he] at hg
    obtain ⟨w,hw,ht⟩ := hg
    obtain rfl : r = w := Option.some.inj hw
    exact ⟨x,y,_,s,hx,ht,equation_model ha,equation_model hb,h.coordinates hd hx he⟩

end Septic.Deformation

import Septic.BuiltSections
import Septic.BuiltCycles
import Septic.JointFactor

/-! Записка 49, §7. Оба направления совместного разложения имеют построения из отображений кривых. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F B C N M : Type} [Field F] [Field B] [Field C] [Field N] [Field M]
    [Algebra F B] [Algebra F C] [Algebra F N] [Algebra F M]
open ConstantCurve WeierstrassCurve Affine Deformation Density InvariantForm Twist
variable {ι : Type} {W : ι → WeierstrassCurve F}
variable {j : B →ₐ[F] C} {P : Family W C} {σ : C →ₐ[F] M} {i : ι}
variable [CharZero C] [CharZero B] [IsAlgClosed F]

open Cubic

theorem built_point_section (hC : CurveField F C) [CharZero F]
    {V : WeierstrassCurve F} (hv : ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ V = model p)
    {T : Points V C} (hm : Moves F T) :
    ∃ (f : Pic0 F C →+ V.toAffine.Point), Represents T f ∧ Built F f ∧
      ∃ (g : V.toAffine.Point →+ Pic0 F C) (d : ℕ), Built F g ∧ 0 < d ∧ ∀ z, f (g z) = d • z := by
  obtain ⟨p,hp,hp',rfl⟩ := hv
  obtain ⟨r,t,hu,hr,ht⟩ := coordinates_model hp hp' hm
  obtain ⟨o,hc⟩ := hu.chart
  let c := transfer hu.quadratic.1 hC (coordinates T).val
  have he := hc.represents hC c
  have hrep := Eq.mp (congrArg (fun S => Represents S (hc.toPoint c))
    (generic_coordinates hm hr ht hc.point)) he
  refine ⟨_,hrep,(Built.abelInv hc).comp (.push _ _ _),
    c.pull.comp hc.abelEquiv.toAddMonoidHom,c.degree,
    (Built.pull _ _ _).comp (.abel hc),c.positive,?_⟩
  intro z
  change hc.abelEquiv.symm (c.push (c.pull (hc.abelEquiv z))) = _
  rw [c.formula,map_nsmul,AddEquiv.symm_apply_apply]

theorem built_joint [CharZero F] [CharZero M] [Fintype ι]
    (hB : CurveField F B) (hC : CurveField F C) (ht : Algebra.trdeg F M = 1)
    (j : B →ₐ[F] C) (σ : C →ₐ[F] M)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    (hm : ∀ i, Moves F (P i))
    (hs : ∀ X : Family W M, ∃ z : Cycles F C M, restrictCycles j z = 0 ∧
      ∀ k, sample (P k) z = X k) :
    BuiltFactor F (Pic0 F B × ((i : ι) → (W i).toAffine.Point)) (Pic0 F C) := by
  let b := transfer hB hC j
  choose f hf hF hg using fun k => built_point_section hC (hw k) (hm k)
  have hc : BuiltColumns F b.push f := by
    intro i
    obtain ⟨z,hz⟩ := isolate_of_onto hs σ i
    obtain ⟨l,n,hL,hn,hl⟩ := hg i
    exact hz.built_column hB hC ht b hf hL hn hl
  exact hc.factor b.positive b.formula (.push hB hC j) (.pull hB hC j) hF

end Septic.Pic

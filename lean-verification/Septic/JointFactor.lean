import Septic.ClassSeparation
import Septic.DiagonalSections
import Septic.MovingAction

/-! Записка 49, §7. Из сюръективности на циклах следует совместное выделение факторов на группах классов. -/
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

theorem point_section (hC : CurveField F C) [CharZero F]
    {V : WeierstrassCurve F} (hv : ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ V = model p)
    {T : Points V C} (hm : Moves F T) :
    ∃ (f : Pic0 F C →+ V.toAffine.Point), Represents T f ∧
      ∃ (g : V.toAffine.Point →+ Pic0 F C) (d : ℕ), 0 < d ∧ ∀ z, f (g z) = d • z := by
  obtain ⟨p,hp,hp',rfl⟩ := hv
  exact moving_action hC hp hp' hm

theorem joint_columns [CharZero F] [CharZero M]
    (hB : CurveField F B) (hC : CurveField F C) (ht : Algebra.trdeg F M = 1)
    (b : Transfer j) (σ : C →ₐ[F] M)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    (hm : ∀ i, Moves F (P i))
    (hs : ∀ X : Family W M, ∃ z : Cycles F C M, restrictCycles j z = 0 ∧
      ∀ k, sample (P k) z = X k) :
    ∃ f : (k : ι) → Pic0 F C →+ (W k).toAffine.Point,
      (∀ k, Represents (P k) (f k)) ∧ Columns b.push f := by
  choose f hf hg using fun k => point_section hC (hw k) (hm k)
  refine ⟨f,hf,?_⟩
  intro i
  obtain ⟨z,hz⟩ := isolate_of_onto hs σ i
  obtain ⟨l,n,hn,hl⟩ := hg i
  exact hz.column hB hC ht b hf hn hl

theorem joint_factor [CharZero F] [CharZero M] [Fintype ι]
    (hB : CurveField F B) (hC : CurveField F C) (ht : Algebra.trdeg F M = 1)
    (j : B →ₐ[F] C) (σ : C →ₐ[F] M)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    (hm : ∀ i, Moves F (P i))
    (hs : ∀ X : Family W M, ∃ z : Cycles F C M, restrictCycles j z = 0 ∧
      ∀ k, sample (P k) z = X k) :
    Factor (Pic0 F B × ((i : ι) → (W i).toAffine.Point)) (Pic0 F C) := by
  let b := transfer hB hC j
  obtain ⟨f,_,hc⟩ := joint_columns hB hC ht b σ hw hm hs
  exact hc.factor b.positive b.formula

end Septic.Pic

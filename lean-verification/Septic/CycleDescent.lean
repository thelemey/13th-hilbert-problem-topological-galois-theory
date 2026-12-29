import Septic.CycleField

/-! Записка 49, §7. Спуск одновременно с выбором исходной общей точки и сохранение образов циклов. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F B C N M : Type} [Field F] [Field B] [Field C] [Field N] [Field M]
    [Algebra F B] [Algebra F C] [Algebra F N] [Algebra F M]
open ConstantCurve WeierstrassCurve Affine Deformation Density InvariantForm Twist

noncomputable def restrictCycles (j : B →ₐ[F] C) :
    Cycles F C M →+ Cycles F B M := FreeAbelianGroup.map (fun σ => σ.comp j)

noncomputable def sample {V : WeierstrassCurve F} (P : Points V C) :
    Cycles F C M →+ Points V M := FreeAbelianGroup.lift fun σ => Point.map σ P

theorem restrict_extend (j : B →ₐ[F] C) (i : N →ₐ[F] M) (z : Cycles F C N) :
    restrictCycles j (extendCycles C i z) = extendCycles B i (restrictCycles j z) := by
  have he : (restrictCycles j).comp (extendCycles C i) =
      (extendCycles B i).comp (restrictCycles j) := by
    apply FreeAbelianGroup.lift_ext
    intro σ
    simp only [AddMonoidHom.comp_apply,restrictCycles,extendCycles,FreeAbelianGroup.map_of_apply]
    rfl
  exact DFunLike.congr_fun he z

theorem sample_extend {V : WeierstrassCurve F} (P : Points V C)
    (i : N →ₐ[F] M) (z : Cycles F C N) :
    sample P (extendCycles C i z) = Point.map i (sample P z) := by
  have he : (sample P).comp (extendCycles C i) = (Point.map i).comp (sample P) := by
    apply FreeAbelianGroup.lift_ext
    intro σ
    simp only [AddMonoidHom.comp_apply,sample,extendCycles,FreeAbelianGroup.map_of_apply,
      FreeAbelianGroup.lift_apply_of,Point.map_map]
  exact DFunLike.congr_fun he z

theorem cycle_curve (hC : CurveField F C) (ht : Algebra.trdeg F M = 1)
    (σ : C →ₐ[F] M) (z : Cycles F C M) :
    ∃ D : IntermediateField F M, CurveField F D ∧
      ∃ (j : C →ₐ[F] D) (u : Cycles F C D), D.val.comp j = σ ∧ extendCycles C D.val u = z := by
  obtain ⟨L,hL,hz⟩ := cycle_field hC z
  obtain ⟨T,hT,hσ⟩ := finite_image hC σ
  let D := L ⊔ T
  let j : C →ₐ[F] D := σ.codRestrict D.toSubalgebra (fun x => (show T ≤ D from le_sup_right) (hσ x))
  obtain ⟨u,hu⟩ := hz D le_sup_left
  refine ⟨D,⟨top_fg (fg_sup hL hT),?_⟩,j,u,rfl,hu⟩
  exact le_antisymm ((trdeg_le_of_injective D.val D.val.injective).trans ht.le)
    (hC.trdeg.ge.trans (trdeg_le_of_injective j j.injective))

end Septic.Pic

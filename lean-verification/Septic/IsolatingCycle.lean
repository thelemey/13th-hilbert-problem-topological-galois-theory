import Septic.CycleDescent

/-! Записка 49, §7. Цикл, выделяющий одну координату, можно выбрать над конечным накрытием. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F B C N M : Type} [Field F] [Field B] [Field C] [Field N] [Field M]
    [Algebra F B] [Algebra F C] [Algebra F N] [Algebra F M]
open ConstantCurve WeierstrassCurve Affine Deformation Density InvariantForm Twist
variable {ι : Type} {W : ι → WeierstrassCurve F}
variable {j : B →ₐ[F] C} {P : Family W C} {σ : C →ₐ[F] M} {i : ι}

def Isolates (j : B →ₐ[F] C) (P : Family W C)
    (σ : C →ₐ[F] M) (i : ι) (z : Cycles F C M) : Prop :=
  restrictCycles j z = 0 ∧ sample (P i) z = Point.map σ (P i) ∧
    ∀ k, k ≠ i → sample (P k) z = 0

theorem Isolates.descend (hC : CurveField F C) (ht : Algebra.trdeg F M = 1)
    {z : Cycles F C M} (h : Isolates j P σ i z) :
    ∃ D : IntermediateField F M, CurveField F D ∧
      ∃ (τ : C →ₐ[F] D) (u : Cycles F C D), Isolates j P τ i u := by
  obtain ⟨D,hD,τ,u,rfl,rfl⟩ := cycle_curve hC ht σ z
  refine ⟨D,hD,τ,u,?_,?_,?_⟩
  · apply extend_injective D.val
    rw [← restrict_extend,h.1,map_zero]
  · apply Point.map_injective D.val
    exact (sample_extend (P i) D.val u).symm.trans
      (h.2.1.trans (Point.map_map τ D.val (P i)).symm)
  intro k hk
  apply Point.map_injective D.val
  exact (sample_extend (P k) D.val u).symm.trans
    ((h.2.2 k hk).trans (map_zero (Point.map D.val)).symm)

theorem isolate_of_onto
    (hs : ∀ X : Family W M, ∃ z : Cycles F C M, restrictCycles j z = 0 ∧
      ∀ k, sample (P k) z = X k) (σ : C →ₐ[F] M) (i : ι) :
    ∃ z : Cycles F C M, Isolates j P σ i z := by
  obtain ⟨z,hz,he⟩ := hs (singlePoint W M i (Point.map σ (P i)))
  refine ⟨z,hz,?_,?_⟩
  · simpa [singlePoint,axisHom] using he i
  intro k hk
  simpa [singlePoint,axisHom,hk] using he k

theorem sample_evaluate {D : IntermediateField F M} (X : Family W D)
    (z : Cycles F D M) (k : ι) : sample (X k) z = evaluate X z k := by
  let f : Family W M →+ Points (W k) M :=
    { toFun := fun Y => Y k, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have he : sample (X k) = f.comp (evaluate X) := by
    apply FreeAbelianGroup.lift_ext
    intro τ
    rw [AddMonoidHom.comp_apply,sample,evaluate,
      FreeAbelianGroup.lift_apply_of,FreeAbelianGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun he z

end Septic.Pic

import Septic.RelativeForms
import Mathlib.GroupTheory.FreeAbelianGroup

/-! Записка 49, §7. Циклы на непостоянных точках кривой и прямой образ. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F} {L : IntermediateField F M} {u : M}

abbrev Cycles (F K M : Type) [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M] :=
  FreeAbelianGroup (K →ₐ[F] M)

noncomputable def cycleDegree (F K M : Type) [Field F] [Field K] [Field M]
    [Algebra F K] [Algebra F M] : Cycles F K M →+ ℤ :=
  FreeAbelianGroup.lift fun _ => 1

variable {K : IntermediateField F M}

noncomputable def push (h : L ≤ K) : Cycles F K M →+ Cycles F L M :=
  FreeAbelianGroup.map (fun σ => σ.comp (inclusion h))

theorem push_degree (h : L ≤ K) (z : Cycles F K M) :
    cycleDegree F L M (push h z) = cycleDegree F K M z := by
  have hh : (cycleDegree F L M).comp (push h) = cycleDegree F K M := by
    apply FreeAbelianGroup.lift_ext
    intro σ
    simp only [AddMonoidHom.comp_apply,push,FreeAbelianGroup.map_of_apply,cycleDegree,
      FreeAbelianGroup.lift_apply_of]
  exact DFunLike.congr_fun hh z

theorem curve_embedding_extend {L K : Type} [Field L] [Field K] [Algebra F L] [Algebra F K]
    [IsAlgClosed M] (hL : CurveField F L) (hK : CurveField F K)
    (j : L →ₐ[F] K) (σ : L →ₐ[F] M) : ∃ τ : K →ₐ[F] M, τ.comp j = σ := by
  letI : Algebra L K := j.toRingHom.toAlgebra
  letI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  letI : Algebra.IsAlgebraic L K := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have hh := add_le_add (le_refl (Algebra.trdeg F L)) (Cardinal.one_le_iff_ne_zero.mpr hn)
    rw [trdeg_add_eq,hK.trdeg,hL.trdeg] at hh
    norm_num at hh
  letI : Algebra L M := σ.toRingHom.toAlgebra
  letI : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun c => (σ.commutes c).symm
  let τ : K →ₐ[L] M := IsAlgClosed.lift
  exact ⟨τ.restrictScalars F,AlgHom.ext (fun a => τ.commutes a)⟩

theorem push_surjective [IsAlgClosed M] (hL : CurveField F L) (hK : CurveField F K)
    (hl : L ≤ K) : Function.Surjective (push hl) := by
  choose t ht using curve_embedding_extend (M := M) hL hK (inclusion hl)
  have hh : (push hl).comp (FreeAbelianGroup.map t) = AddMonoidHom.id (Cycles F L M) := by
    apply FreeAbelianGroup.lift_ext
    intro σ
    simp only [AddMonoidHom.comp_apply,push,FreeAbelianGroup.map_of_apply,ht,
      AddMonoidHom.id_apply]
  exact fun z => ⟨_,DFunLike.congr_fun hh z⟩

end Septic.ConstantCurve

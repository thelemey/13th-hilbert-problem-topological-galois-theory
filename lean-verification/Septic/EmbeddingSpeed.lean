import Septic.BranchDerivation
import Septic.DifferentialBasis

/-! Записка 49, §7. На алгебраически замкнутом поле
степени трансцендентности один вложение меняет дифференцирование
на один общий множитель. -/
namespace Septic.InvariantForm
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]

open IntermediateField

theorem onto [IsAlgClosed M] (ht : Algebra.trdeg F M = 1) (σ : M →ₐ[F] M) :
    Function.Bijective σ := by
  let B := σ.fieldRange
  let e : M ≃ₐ[F] B := AlgEquiv.ofInjectiveField σ
  have hb : Algebra.trdeg F B = 1 := e.trdeg_eq.symm.trans ht
  letI : Algebra.IsAlgebraic B M := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have hh := add_le_add (le_refl (Algebra.trdeg F B)) (Cardinal.one_le_iff_ne_zero.mpr hn)
    rw [trdeg_add_eq,ht,hb] at hh
    norm_num at hh
  letI : IsAlgClosed B := IsAlgClosed.of_ringEquiv _ _ e.toRingEquiv
  refine ⟨σ.injective,fun y => ?_⟩
  obtain ⟨z,rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := B) (K := M)).2 y
  exact z.property

theorem rate_nonzero [CharZero M] (ht : Algebra.trdeg F M = 1)
    {d : Derivation F M M} (hd : d ≠ 0) {x : M} (hx : Transcendental F x) : d x ≠ 0 := by
  have hb : IsTranscendenceBasis F ![x] :=
    (algebraicIndependent_iff_transcendental.mpr hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by simp [ht])
  exact fun h => hd (derivation_zero_of_basis hb d (by intro i; fin_cases i; exact h))

theorem common_factor [IsAlgClosed M] [CharZero M] (ht : Algebra.trdeg F M = 1)
    {d : Derivation F M M} (hd : d ≠ 0) (σ : M →ₐ[F] M) :
    ∃ c : M, ∀ x, d (σ x) = c*σ (d x) := by
  let e := AlgEquiv.ofBijective σ (onto ht σ)
  let D := Diagram.pullDerivative e d
  obtain ⟨x,hx⟩ : ∃ x, Transcendental F x := by
    by_contra! h
    haveI : Algebra.IsAlgebraic F M := ⟨fun y => not_not.mp (h y)⟩
    exact one_ne_zero (ht.symm.trans (trdeg_eq_zero (R := F)))
  let u := D x/d x
  have he : D = u • d := by
    apply sub_eq_zero.mp
    by_contra hn
    exact rate_nonzero ht hn hx (by
      rw [Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (rate_nonzero ht hd hx)).symm)
  refine ⟨e u,fun y => ?_⟩
  have hu : e.symm (d (e y)) = u*d y := by
    change D y = u*d y
    rw [he,Derivation.smul_apply,smul_eq_mul]
  exact (e.symm_apply_eq.mp hu).trans (map_mul e _ _)

end Septic.InvariantForm

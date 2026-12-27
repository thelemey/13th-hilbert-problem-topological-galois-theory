import Septic.FormsExt
import Septic.Constants

/-! Записка 41, §11. Действие автоморфизмов над E на старших
дифференциальных формах. В базисе, пришедшем из E, действует только
на коэффициент. -/
namespace Septic
open Module

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [CharZero E] [CharZero M] [Algebra.IsAlgebraic E M] {n : ℕ}

theorem form_action_exists (M : Type) [Field M] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [CharZero M] [Algebra.IsAlgebraic E M] (ht : Algebra.trdeg k E = n) :
    ∃ T : (M ≃ₐ[E] M) → Module.End E (Forms k M n),
      ∀ σ (y : Fin n → M) (a : M), T σ (a • wedge k y) = σ a • wedge k (σ ∘ y) := by
  obtain ⟨x,hx⟩ := finite_coordinates ht
  obtain ⟨d,hd⟩ := coordinates_of_independent hx.1
  choose D hD using fun i => (unique_extension (M := M) (d i)).exists
  let z := algebraMap E M ∘ x
  have hz : IsTranscendenceBasis k z := by
    have hi : AlgebraicIndependent k z :=
      ((IsScalarTower.toAlgHom k E M).algebraicIndependent_iff
        (algebraMap E M).injective).mpr hx.1
    apply hi.isTranscendenceBasis_of_trdeg_le_of_finite
    rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero,ht,Cardinal.mk_fin]
  have hD' (i j) : D j (z i) = if i = j then 1 else 0 := by
    unfold z
    rw [Function.comp_apply,hD j _,hd,apply_ite (algebraMap E M),map_one,map_zero]
  let T (σ : M ≃ₐ[E] M) : Module.End E (Forms k M n) :=
    (σ.toLinearMap.comp ((formEval D).restrictScalars E)).smulRight (wedge k z)
  refine ⟨T,fun σ y a => ?_⟩
  have he : σ (formEval D (wedge k y)) = formEval D (wedge k (σ ∘ y)) := by
    rw [formEval_wedge,formEval_wedge]
    change σ.toAlgHom.toRingHom _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact (hD j).commutes σ (y i)
  change σ (formEval D (a • wedge k y)) • wedge k z = _
  rw [map_smul,smul_eq_mul,map_mul,he,mul_smul,top_form_coordinates hz hD']

end Septic

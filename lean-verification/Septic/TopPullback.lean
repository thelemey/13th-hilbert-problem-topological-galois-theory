import Septic.FormsExt
import Septic.Constants

/-! Записка 40, §2. Естественное отображение старших форм при
алгебраическом расширении существует, единственно и инъективно. -/
namespace Septic
open Module

variable {k M P : Type} [Field k] [Field M] [Field P]
    [Algebra k M] [Algebra k P] [Algebra M P] [IsScalarTower k M P]
    [CharZero M] [CharZero P] [Algebra.IsAlgebraic M P] {n : ℕ}

theorem top_pullback (ht : Algebra.trdeg k M = n) :
    ∃! f : Forms k M n →ₗ[M] Forms k P n,
      ∀ y : Fin n → M, f (wedge k y) = wedge k (algebraMap M P ∘ y) := by
  obtain ⟨x,hx⟩ := finite_coordinates ht
  obtain ⟨d,hd⟩ := coordinates_of_independent hx.1
  choose D hD using fun i => (unique_extension (M := P) (d i)).exists
  let z := algebraMap M P ∘ x
  have hz : IsTranscendenceBasis k z := by
    have hi : AlgebraicIndependent k z :=
      ((IsScalarTower.toAlgHom k M P).algebraicIndependent_iff
        (algebraMap M P).injective).mpr hx.1
    apply hi.isTranscendenceBasis_of_trdeg_le_of_finite
    rw [← trdeg_add_eq k M,trdeg_eq_zero (R := M),add_zero,ht,Cardinal.mk_fin]
  have hD' (i j) : D j (z i) = if i = j then 1 else 0 := by
    unfold z
    rw [Function.comp_apply,hD j _,hd,apply_ite (algebraMap M P),map_one,map_zero]
  let f : Forms k M n →ₗ[M] Forms k P n := (formEval d).smulRight (wedge k z)
  have he (y : Fin n → M) : f (wedge k y) = wedge k (algebraMap M P ∘ y) := by
    rw [← top_form_coordinates hz hD' (wedge k (algebraMap M P ∘ y))]
    change formEval d (wedge k y) • wedge k z = _
    rw [← IsScalarTower.algebraMap_smul P,formEval_wedge,formEval_wedge,RingHom.map_det]
    congr 2
    ext i j
    exact (hD j (y i)).symm
  exact ⟨f,he,fun g hg => top_form_ext hx ((hg x).trans (he x).symm)⟩

omit [Algebra.IsAlgebraic M P] in
theorem top_pullback_injective (ht : Algebra.trdeg k M = n)
    (f : Forms k M n →ₗ[M] Forms k P n)
    (hf : ∀ y : Fin n → M, f (wedge k y) = wedge k (algebraMap M P ∘ y)) :
    Function.Injective f := by
  obtain ⟨x,hx⟩ := finite_coordinates ht
  obtain ⟨d,hd⟩ := coordinates_of_independent hx.1
  have hn : wedge k (algebraMap M P ∘ x) ≠ 0 :=
    (wedge_ne_iff_independent k _).mpr
      (((IsScalarTower.toAlgHom k M P).algebraicIndependent_iff
        (algebraMap M P).injective).mpr hx.1)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  rw [← top_form_coordinates hx hd w,map_smul,hf,← IsScalarTower.algebraMap_smul P] at hw
  have hh := (map_eq_zero (algebraMap M P)).mp ((smul_eq_zero.mp hw).resolve_right hn)
  rw [← top_form_coordinates hx hd w,hh,zero_smul]

end Septic

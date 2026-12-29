import Septic.OrbitMean
import Septic.ParameterObstruction

/-! Записка 49, §7. Уравнение изменения короткой кубики
не имеет решения даже в алгебраическом замыкании F(x). -/
namespace Septic.Deformation
open Polynomial IntermediateField
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    [CharZero F] [CharZero M] [IsAlgClosed F] [IsAlgClosed M]
    {x v : M} {u l b : F}

theorem algebraic_obstruction (ht : Algebra.trdeg F M = 1) (hx : Transcendental F x)
    (d : Derivation F M M) (hd : d x = 1) (h₀ : u ≠ 0) (h₁ : u+1 ≠ 0)
    (he : 2*aeval x (cubic u)*d v - aeval x (derivative (cubic u))*v =
      aeval x (variation u l b)) : b = 0 := by
  let K := F⟮x⟯
  have hb : IsTranscendenceBasis F ![x] :=
    (algebraicIndependent_iff_transcendental.mpr hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by simp [ht])
  letI : Algebra.IsAlgebraic K M := by
    have hh := hb.isAlgebraic_field
    have hs : Set.range ![x] = {x} := by ext z; simp [eq_comm]
    rw [hs] at hh
    exact hh
  letI : IsAlgClosure K M := ⟨inferInstance,inferInstance⟩
  letI : IsGalois K M := ⟨⟩
  have hc (σ : M ≃ₐ[K] M) (y) : σ (d y) = d (σ y) := by
    have hs : σ x = x := σ.commutes ⟨x,mem_adjoin_simple_self _ _⟩
    exact Diagram.fixed_derivative hb (σ.restrictScalars F) d
      (by intro i; fin_cases i; exact hs) (by intro i; fin_cases i; simp [hd]) y
  have hm (p : F[X]) : aeval x p ∈ K := by
    let t : K := ⟨x,mem_adjoin_simple_self _ _⟩
    exact (show K.val (aeval t p) = aeval x p from (aeval_algHom_apply K.val t p).symm) ▸
      (show K.val (aeval t p) ∈ K from (aeval t p).property)
  obtain ⟨y,hy,hh⟩ := average d hc (K.mul_mem (by simp) (hm _)) (hm _) (hm _) he
  exact parameter_obstruction hx hy d hd h₀ h₁ hh

end Septic.Deformation

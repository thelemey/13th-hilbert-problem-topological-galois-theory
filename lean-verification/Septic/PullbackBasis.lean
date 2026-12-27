import Septic.AlgebraicTransport

/-! Записка 44, §9. При смене базиса образ поля констант
алгебраичен над полем новых параметров. -/
namespace Septic
open IntermediateField
variable {F k Ω ι : Type} [Field F] [Field k] [Field Ω] [Algebra F k] [Algebra k Ω]
    [Algebra F Ω] [IsScalarTower F k Ω]

theorem pullback_basis {v : ι → k} {y : ι → Ω}
    (hv : IsTranscendenceBasis F v) (σ : Ω ≃ₐ[F] Ω)
    (hy : ∀ i, σ (y i) = algebraMap k Ω (v i)) (a : k) :
    IsAlgebraic (adjoin F (Set.range y)) (σ.symm (algebraMap k Ω a)) := by
  let D := adjoin F (Set.range y)
  let μ := σ.symm.toRingEquiv.toRingHom.comp (algebraMap k Ω)
  letI : Algebra.IsAlgebraic (adjoin F (Set.range v)) k := hv.isAlgebraic_field
  have ha := Algebra.IsAlgebraic.isAlgebraic (R := adjoin F (Set.range v)) a
  apply transport_adjoin μ _ _ ha
  · intro b
    change IsAlgebraic D (σ.symm (algebraMap k Ω (algebraMap F k b)))
    rw [← IsScalarTower.algebraMap_apply,σ.symm.commutes]
    exact algebraic_mem_of (D.algebraMap_mem b)
  · rintro _ ⟨i,rfl⟩
    change IsAlgebraic D (σ.symm (algebraMap k Ω (v i)))
    rw [← hy,σ.symm_apply_apply]
    exact algebraic_mem_of (subset_adjoin F _ (Set.mem_range_self i))

end Septic

import Septic.ParameterField
import Septic.SectionAutomorphism

/-! Записка 44, §9. Автоморфизм исходного поля, фиксирующий
две функции, сохраняется после добавления общего сечения. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F E Ω : Type} [Field F] [IsAlgClosed F] [Field E] [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra F E] [Algebra F Ω] [Algebra E Ω]
    [IsScalarTower F E Ω] {t : Ω} {f g : E}

theorem lift_section (hi : AlgebraicIndependent F ![f,g]) (ht : Transcendental E t)
    (e : E ≃ₐ[F] E) (hf : e f = f) (hg : e g = g) :
    ∃ τ : Ω ≃+* Ω, (∀ a : E, τ (algebraMap E Ω a) = algebraMap E Ω (e a)) ∧
      ∀ b : Ω, IsAlgebraic F⟮t,intercept t f g⟯ b → τ b = b := by
  let M := E⟮t⟯
  let z : M := ⟨t,mem_adjoin_simple_self E t⟩
  letI : IsScalarTower F M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨μ,hμ,hz⟩ := parameter_motion ht ht z.property z.property e.toRingEquiv
  have hc (a : F) : μ (algebraMap F M a) = algebraMap F M a := by
    rw [IsScalarTower.algebraMap_apply F E M,hμ]
    exact congrArg (algebraMap E M) (e.commutes a)
  let σ : M ≃ₐ[F] M := AlgEquiv.ofRingEquiv hc
  have hs : σ z = z := Subtype.ext hz
  have hu : σ (intercept z f g) = intercept z f g := by
    rw [intercept,map_add,map_mul,hs]
    change μ _ + z * μ _ = _
    rw [hμ,hμ]
    change algebraMap E M (e f) + z * algebraMap E M (e g) = _
    rw [hf,hg]
  have hz' : Transcendental E z :=
    (transcendental_algebraMap_iff (algebraMap M Ω).injective).mp ht
  obtain ⟨τ,hτ,hd⟩ := section_automorphism (Ω := Ω) hi hz' (simple_generates E t) σ hs hu
  refine ⟨τ,fun a => ?_,fun b hb => hd b ?_⟩
  · rw [IsScalarTower.algebraMap_apply E M Ω, hτ]
    exact congrArg (algebraMap M Ω) (hμ a)
  · let D : IntermediateField F (M.restrictScalars F) :=
      adjoin F ({z,intercept z f g} : Set M)
    apply algebraic_inside D
    unfold D
    rw [lift_adjoin,Set.image_insert_eq,Set.image_singleton]
    exact hb

end Septic

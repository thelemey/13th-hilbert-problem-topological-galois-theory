import Septic.LiftSection
import Septic.SecondPencil

/-! Записка 44, §9. Действие на поле, полученном расширением
констант, и поточечная фиксация новой базы. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F Ω] [Algebra E Ω]

theorem stable_adjoin {s : Set Ω} (σ : Ω ≃ₐ[F] Ω) (hs : σ '' s = s) :
    ∃ e : adjoin F s ≃ₐ[F] adjoin F s, ∀ x : adjoin F s, (e x : Ω) = σ x := by
  have he : (adjoin F s).map σ.toAlgHom = adjoin F s := by
    rw [adjoin_map]
    exact congrArg (adjoin F) hs
  exact ⟨((adjoin F s).equivMap σ.toAlgHom).trans (equivOfEq he),fun _ => rfl⟩

theorem action_over_constants (σ : Ω ≃+* Ω) (e : E ≃+* E)
    (hc : ∀ a : F, σ (algebraMap F Ω a) = algebraMap F Ω a)
    (he : ∀ a : E, σ (algebraMap E Ω a) = algebraMap E Ω (e a)) :
    let S := adjoin F (Set.range (algebraMap E Ω))
    ∃ τ : S ≃ₐ[F] S, ∀ x : S, (τ x : Ω) = σ x := by
  intro S
  let μ : Ω ≃ₐ[F] Ω := AlgEquiv.ofRingEquiv hc
  apply stable_adjoin μ
  rw [← Set.range_comp]
  have hu : μ ∘ algebraMap E Ω = algebraMap E Ω ∘ e := funext he
  rw [hu,Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]

variable [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed F] {D : IntermediateField F Ω}
    {f h t : Ω}

theorem lift_section_inside (hf : f ∈ D) (hh : h ∈ D)
    (hi : AlgebraicIndependent F ![f,h]) (ht : Transcendental D t)
    (e : D ≃ₐ[F] D) (hu : (e ⟨f,hf⟩ : Ω) = f) (hv : (e ⟨h,hh⟩ : Ω) = h) :
    ∃ τ : Ω ≃+* Ω, (∀ a : D, τ a = (e a : Ω)) ∧
      ∀ b : Ω, IsAlgebraic F⟮t,f+t*h⟯ b → τ b = b := by
  let y : Fin 2 → D := ![⟨f,hf⟩,⟨h,hh⟩]
  have hy : D.val ∘ y = ![f,h] := by funext i; fin_cases i <;> rfl
  have hi' : AlgebraicIndependent F y := by
    apply AlgebraicIndependent.of_comp D.val
    rw [hy]
    exact hi
  let v : D := ⟨f,hf⟩
  let w : D := ⟨h,hh⟩
  have he : intercept t v w = f+t*h := rfl
  rw [← he]
  exact lift_section (Ω := Ω) (f := v) (g := w) hi' ht e (Subtype.ext hu) (Subtype.ext hv)

end Septic

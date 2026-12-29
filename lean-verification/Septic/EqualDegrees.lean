import Septic.LineTransport
import Septic.PolynomialCriterion

/-! Записка 51. Равенство степеней и независимость обоих множеств от метки. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}

theorem trans_image (σ : M ≃ₐ[F] M) (hx : Transcendental F x) : Transcendental F (σ x) :=
  fun ha => hx ((isAlgebraic_algHom_iff σ.toAlgHom σ.injective).mp ha)

theorem degree_image [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (σ : M ≃ₐ[F] M) (hx : Transcendental F x) :
    finrank F⟮σ x⟯ M = finrank F⟮x⟯ M := by
  obtain ⟨S,hs⟩ := fiber_support h (trans_image σ hx) none
  obtain ⟨T,ht⟩ := fiber_support h hx none
  rw [← hs.degree,← ht.degree]
  apply sum_nbij' (fun v => v.comap σ.toRingEquiv.toRingHom)
    (fun v => v.comap σ.symm.toRingEquiv.toRingHom)
  · intro v hv
    obtain ⟨hv,hm⟩ := (hs.mem v).mp hv
    exact (ht.mem _).mpr ⟨line_pull (τ:=RingEquiv.refl F) (σ:=σ.toRingEquiv)
      σ.commutes hv,hm⟩
  · intro v hv
    obtain ⟨hv,hm⟩ := (ht.mem v).mp hv
    refine (hs.mem _).mpr ⟨line_pull (τ:=RingEquiv.refl F) (σ:=σ.symm.toRingEquiv)
      σ.symm.commutes hv,at_infinity.mpr ?_⟩
    change 1 < v (σ.symm (σ x))
    rw [σ.symm_apply_apply]
    exact at_infinity.mp hm
  · intro v _
    ext z
    exact congrArg v (σ.apply_symm_apply z)
  · intro v _
    ext z
    exact congrArg v (σ.symm_apply_apply z)
  · exact fun _ _ => rfl

def Moves (F : Type) [Field F] [Algebra F M] (X : Label → M) : Prop :=
  ∀ g : A7, ∃ σ : M ≃ₐ[F] M, ∀ i, σ (X i) = X (g • i)

theorem Moves.transport (r : Moves F X) (i j : Label) :
    (∃ σ : M ≃ₐ[F] M, σ (X i) = X j) ∧
    evenValues F (X i) ⊆ evenValues F (X j) ∧ poleImages F X i ⊆ poleImages F X j := by
  obtain ⟨g,rfl⟩ := moveLabel i j
  obtain ⟨σ,hσ⟩ := r g
  have hc : ∀ a : F, σ.toRingEquiv (algebraMap F M a) =
      algebraMap F M (RingEquiv.refl F a) := σ.commutes
  refine ⟨⟨σ,hσ i⟩,fun a ha => ?_,fun a ha => ?_⟩
  · rw [← hσ]
    have he := even_map (σ:=σ.toRingEquiv) (τ:=RingEquiv.refl F) hc ha
    cases a <;> exact he
  have he := poles_map (σ:=σ.toRingEquiv) (τ:=RingEquiv.refl F) (g:=g) hc hσ ha
  cases a <;> exact he

end Septic.Parameters

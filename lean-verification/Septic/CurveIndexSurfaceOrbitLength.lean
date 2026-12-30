import Septic.CurveIndexSurfaceLift

/-! Записка 04. §7. Точная степень по одной конечной орбите в алгебраически замкнутом надполе. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open IntermediateField Cost Motions Module
open scoped Classical IntermediateField
variable {K M : Type} [Field K] [Field M] [Algebra K M] [IsAlgClosed M] [CharZero K] [CharZero M]

theorem single_orbit {I : Type} [Finite I] {S : Set (I → M)} {x : I → M}
    (hS : 0 < Nat.card S)
    (hc : ∀ σ : M ≃ₐ[K] M, σ ∘ x ∈ S)
    (ht : ∀ y ∈ S, ∃ σ : M ≃ₐ[K] M, σ ∘ x = y) :
    FiniteDimensional K (adjoin K (Set.range x)) ∧
    finrank K (adjoin K (Set.range x)) = Nat.card S := by
  letI : Finite S := (Nat.card_pos_iff.mp hS).2
  letI : Fintype S := Fintype.ofFinite S
  let D := adjoin K (Set.range x)
  obtain ⟨hp,hu⟩ := orbit_degree (P:=fun y => y ∈ S) (Function.Embedding.refl S) hc
  letI : FiniteDimensional K D := Module.finite_of_finrank_pos hp
  choose σ hσ using ht
  let g (y : S) : D →ₐ[K] M := (σ y.val y.property).toAlgHom.comp D.val
  have hi : Function.Injective g := by
    intro y z he
    apply Subtype.ext
    rw [← hσ y.val y.property,← hσ z.val z.property]
    exact funext fun i => DFunLike.congr_fun he (innerPoint K x i)
  have he := Fintype.card_le_of_injective g hi
  rw [AlgHom.card] at he
  exact ⟨inferInstance,by rw [Nat.card_eq_fintype_card];exact le_antisymm hu he⟩

end Septic.CurveIndex

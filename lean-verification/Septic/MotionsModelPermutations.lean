import Septic.MotionsRootPermutations
import Septic.NinetyRestrictedAction

/-! Записка 61. §6. Действие на малой модели и тот же образ на корнях. -/
namespace Septic.Motions
open IntermediateField Polynomial
open scoped Classical IntermediateField
variable {k E H : Type} [Field k] [Field E] [Group H] [Algebra k E]
    {σ : H →* (E ≃ₐ[k] E)} {n m d : ℕ} {x : Fin n → E} {f : E[X]}
variable {S : Set E} {G : Subgroup (Equiv.Perm (Fin n))}

theorem model_permutations (K : Type) [Field K] [Algebra K k] [Algebra K E]
    [IsScalarTower K k E] (hi : Function.Injective x) (hx : Set.range x ⊆ S)
    (he : adjoin k S = ⊤) (hs : ∀ s, ∀ a ∈ S, σ s a ∈ S)
    (hg : ∀ s, ∃ g : G, ∀ j, σ s (x j) = x (g.val j)) :
    let L := adjoin K S
    ∃ (y : Fin n → L) (ρ : H →* (L ≃ₐ[K] L)),
      Function.Injective y ∧ algebraMap L E ∘ y = x ∧
      adjoin k (Set.range (algebraMap L E)) = ⊤ ∧
      (∀ s a, σ s (algebraMap L E a) = algebraMap L E (ρ s a)) ∧
      ∀ s, ∃ g : G, ∀ j, ρ s (y j) = y (g.val j) := by
  intro L
  let y (j : Fin n) : L := ⟨x j,subset_adjoin K _ (hx (Set.mem_range_self j))⟩
  have hb (s : H) : L ≤ L.comap ((σ s).restrictScalars K).toAlgHom :=
    adjoin_le_iff.mpr (fun x ha => subset_adjoin K S (hs s x ha))
  let ρ := restricted σ L (fun s _ ha => hb s ha)
  have ht : adjoin k (Set.range (algebraMap L E)) = ⊤ := by
    apply top_le_iff.mp
    rw [← he]
    exact adjoin.mono k _ _ (fun b h => ⟨⟨b,subset_adjoin K S h⟩,rfl⟩)
  refine ⟨y,ρ,fun _ _ h => hi (congrArg Subtype.val h),rfl,ht,fun _ _ => rfl,fun s => ?_⟩
  obtain ⟨g,hg'⟩ := hg s
  exact ⟨g,fun j => Subtype.ext (hg' j)⟩

end Septic.Motions

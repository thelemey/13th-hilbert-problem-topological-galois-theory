import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Card
import Septic.PricePrimeSwap

/-! Записка 58. §§5–7. Стабилизатор подмножества и два симметрических сомножителя. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {α : Type*}

noncomputable def splitPerms (s : Set α) : Subgroup (Perm α) :=
  (subtypeCongrHom (· ∈ s)).range

theorem mem_split {s : Set α} {g : Perm α} :
    g ∈ splitPerms s ↔ ∀ x, x ∈ s ↔ g x ∈ s := by
  constructor
  · rintro ⟨⟨u,v⟩,rfl⟩ x
    change x ∈ s ↔ u.subtypeCongr v x ∈ s
    by_cases h : x ∈ s
    · rw [Perm.subtypeCongr.left_apply u v h]
      exact iff_of_true h (u ⟨x,h⟩).property
    rw [Perm.subtypeCongr.right_apply u v h]
    exact iff_of_false h (v ⟨x,h⟩).property
  intro h
  let u : Perm s := subtypeEquiv g h
  let v : Perm (↥(sᶜ)) := subtypeEquiv g (fun x => not_congr (h x))
  refine ⟨(u,v),?_⟩
  apply Perm.ext
  intro x
  change u.subtypeCongr v x = g x
  by_cases hx : x ∈ s
  · rw [Perm.subtypeCongr.left_apply u v hx];rfl
  rw [Perm.subtypeCongr.right_apply u v hx];rfl

noncomputable def splitEquiv (s : Set α) : (Perm s × Perm (↥(sᶜ))) ≃* splitPerms s :=
  MulEquiv.ofBijective (subtypeCongrHom (· ∈ s)).rangeRestrict
    ⟨fun _ _ h => subtypeCongrHom_injective _ (congrArg Subtype.val h),
      (subtypeCongrHom (· ∈ s)).rangeRestrict_surjective⟩

theorem split_card [Finite α] (s : Set α) :
    Nat.card (splitPerms s) = s.ncard.factorial * (Nat.card α - s.ncard).factorial := by
  have he := s.ncard_add_ncard_compl
  rw [← Nat.card_congr (splitEquiv s).toEquiv,Nat.card_prod,Nat.card_perm,Nat.card_perm]
  change s.ncard.factorial * (sᶜ).ncard.factorial = _
  rw [show (sᶜ).ncard = Nat.card α - s.ncard by omega]

theorem orbit_split (H : Subgroup (Perm α)) (a : α) : H ≤ splitPerms (orbit H a) := by
  intro g hg
  refine mem_split.mpr fun x => ⟨mem_orbit_of_mem_orbit (⟨g,hg⟩ : H),fun hx => ?_⟩
  change (⟨g,hg⟩ : H) • x ∈ orbit H a at hx
  simpa only [inv_smul_smul] using mem_orbit_of_mem_orbit (⟨g,hg⟩ : H)⁻¹ hx

end Septic.Price

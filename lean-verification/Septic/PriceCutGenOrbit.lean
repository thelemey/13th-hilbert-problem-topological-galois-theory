import Septic.PriceCutGenForms
import Septic.FieldDegrees

/-! Записка 58. §3. Степень элемента с ограниченной орбитой в надполе. -/
namespace Septic.Price
open Cost Descent Finset Module IntermediateField
open scoped Classical IntermediateField
namespace CutGen
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n s : ℕ}
variable {G : Type} [Group G] {R : Rep n M G} {x y z a b : Vec n M} {g : G}
    {c : G → Fin n → Fin n → k} {L E : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000
variable {S : Set (Vec n M)}
variable {P : Type} [Field P] [Algebra k P] {j : P →ₐ[k] M}
    {ρ : G →* (P ≃ₐ[k] P)} {π : (M ≃ₐ[E] M) → G}

theorem degree_bound [CharZero M] [IsAlgClosed M] (t : Fin s → M) {u : M}
    (h : ∀ σ : M ≃ₐ[E] M, ∃ i, σ u = t i) :
    0 < extensionDegree E (enlarge E u) ∧ extensionDegree E (enlarge E u) ≤ s := by
  let Q (f : Unit → M) := ∃ i, f () = t i
  let i (f : Subtype Q) := Classical.choose f.property
  have hi : Function.Injective i := by
    intro f g he
    apply Subtype.ext
    funext a
    cases a
    exact (Classical.choose_spec f.property).trans
      ((congrArg t he).trans (Classical.choose_spec g.property).symm)
  have hh := Cost.orbit_degree (K:=E) (t:=fun _ : Unit => u) (P:=Q)
    (⟨i,hi⟩ : Subtype Q ↪ Fin s) h
  have hr : Set.range (fun _ : Unit => u) = {u} := by ext; simp
  rw [hr,Fintype.card_fin] at hh
  unfold enlarge
  rw [degree_restrict]
  exact hh

theorem twist_ne (hx : x ≠ 0) (σ : M ≃ₐ[E] M) : twist R π σ x ≠ 0 := by
  apply acted_ne
  intro h
  exact hx (funext fun i => σ.injective ((congrFun h i).trans (map_zero σ).symm))

end CutGen

end Septic.Price

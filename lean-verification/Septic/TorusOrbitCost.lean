import Septic.TorusIndex
import Septic.TorusInertiaBound

/-! Записка 57. §§3–4. Потеря знаков на вспомогательном накрытии с произвольным числом орбит. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω}
variable [Finite G] {T : Type} [Finite T] [MulAction G T] {u : List ℕ}

theorem stabilizer_cost (hc : ConstantUnits k V) (h₂ : (2 : Resid V) ≠ 0)
    (hi : Inertial V σ) (π : Projection G n) (H : Subgroup G)
    (he : ∀ g ∈ H, ∀ a ∈ E, σ g a = a)
    (hr : Route E F u) (ht : ∀ g, (∀ a ∈ F, σ g a = a) → π.p g = 0) :
    2 ^ (n-u.sum) ∣ H.index := by
  obtain ⟨m,r,hm,⟨q,hq⟩,s,hs⟩ := π.split H
  have hv : Inertial V (σ.comp H.subtype) := fun g => hi g.val
  have hf : Fixes (σ.comp H.subtype) E := fun g => he g.val g.property
  have hb : r ≤ u.sum := hr.inertia_bound hc h₂ hv hf s
    (fun g hg => hs g (ht g.val hg))
  exact (pow_dvd_pow 2 (show n-u.sum ≤ m by omega)).trans (q.index_dvd H hq)

theorem orbit_cost (hc : ConstantUnits k V) (h₂ : (2 : Resid V) ≠ 0)
    (hi : Inertial V σ) (π : Projection G n)
    (h : ∀ t : T, ∃ E F : IntermediateField k Ω,
      (∀ g : G, g • t = t → ∀ a ∈ E, σ g a = a) ∧ Route E F u ∧
      ∀ g, (∀ a ∈ F, σ g a = a) → π.p g = 0) :
    2 ^ (n-u.sum) ∣ Nat.card T := by
  apply dvd_card_of_stabilizers (G:=G)
  intro t
  obtain ⟨E,F,he,hr,ht⟩ := h t
  exact stabilizer_cost hc h₂ hi π _ he hr ht

end Septic.Torus

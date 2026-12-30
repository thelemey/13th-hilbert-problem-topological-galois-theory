import Septic.TorusCyclicValues
import Septic.TorusRankMap
import Septic.TorusCyclicVector
import Septic.TorusInertiaBound

/-! Записка 57. §2. Ограничение убывания ранга элементарного абелева фактора инерции вдоль произвольной башни. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω} {p : ℕ} (ξ : RootCharacter k p)

namespace RankMap
variable [Fact p.Prime]
include ξ

theorem step_bound [Finite G] (hc : ConstantUnits k V)
    (hi : Inertial V σ) (hd : Fixes σ D) (hz : IsAlgebraic D z)
    (hb : Algebra.trdeg k D ≤ d) (π : RankMap p G n)
    (ht : ∀ g ∈ pointStab σ z, π.p g = 0) : n ≤ d := by
  choose x hn ha he using fun i : Fin n => cyclic_vector ξ hd hz (fun g => π.p g i)
    (fun g h => congrFun (π.mul g h) i) (fun g hg => congrFun (ht g hg) i)
  have hf : Scales ξ σ x := by
    intro i
    obtain ⟨g,hg⟩ := π.onto (fun j => if j = i then 1 else 0)
    exact ⟨g,fun j => by rw [he,hg]⟩
  exact algebraic_bound (independent_of_values hc hn (cyclic_values ξ Fact.out hc hi hf hn)) ha hb

theorem step_split [Finite G] (hc : ConstantUnits k V)
    (hi : Inertial V σ) (hd : Fixes σ D) (hz : IsAlgebraic D z)
    (hb : Algebra.trdeg k D ≤ d) (π : RankMap p G n) :
    ∃ r, n ≤ d+r ∧ ∃ q : RankMap p (pointStab σ z) r,
      ∀ g : pointStab σ z, π.p g.val = 0 → q.p g = 0 := by
  obtain ⟨m,r,he,⟨p,hp⟩,hq⟩ := π.split (pointStab σ z)
  have hm := step_bound ξ hc hi hd hz hb p hp
  exact ⟨r,by omega,hq⟩

theorem route_bound {u : List ℕ} (hr : Route E F u)
    (hc : ConstantUnits k V)
    [Finite G] (hi : Inertial V σ) (he : Fixes σ E) (π : RankMap p G n)
    (ht : ∀ g, (∀ a ∈ F, σ g a = a) → π.p g = 0) : n ≤ u.sum := by
  induction hr generalizing G n with
  | nil =>
    rw [π.trivial (fun g => ht g (he g))]
    exact Nat.zero_le _
  | @cons E A B d u h _ ih =>
    obtain ⟨D,hd,hb,z,hz,rfl⟩ := h
    have hD : Fixes σ D := fun g a ha => he g a (hd ha)
    obtain ⟨r,hr,q,hq⟩ := step_split ξ hc hi hD hz hb π
    have hh : Inertial V (σ.comp (pointStab σ z).subtype) := fun g => hi g.val
    have hu : r ≤ u.sum := ih hh (he.next z) q (fun g hg => hq g (ht g.val hg))
    rw [List.sum_cons]
    exact hr.trans (Nat.add_le_add_left hu d)

end RankMap

end Septic.Torus

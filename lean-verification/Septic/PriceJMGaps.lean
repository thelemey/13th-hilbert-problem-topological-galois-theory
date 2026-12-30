import Septic.PriceJMStandard

/-! Записка 58. §8. Все малые неприводимые представления A₇ и S₇. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
open Equiv.Perm
variable {ρ : G →* Module.End k V} {p : G →* S} {χ : G →* k} {u : Letter → V}

variable [CharZero k] [IsAlgClosed k] [FiniteDimensional k V]

theorem symmetric_gap (r : S →* Module.End k V) (hr : Irred r)
    (hd : 1 < finrank k V) :
    14 ≤ finrank k V ∨
      (finrank k V = 6 ∧ ∃ c : S →* k, Twist c ∧ StandardModel r (MonoidHom.id S) c) := by
  by_cases hh : 14 ≤ finrank k V
  · exact Or.inl hh
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank k V)
  obtain ⟨c,u,hc,hu,he⟩ := symmetric_columns r (Or.inl (lt_of_not_ge hh))
  have ha : EvenAction (MonoidHom.id S) c := fun g hg => ⟨g,rfl,hc.even hg⟩
  have hs := he.standard ha hr hd ⟨6,hu⟩
  exact Or.inr ⟨hs.dimension,c,hc,hs⟩

theorem alternating_gap (r : A →* Module.End k V) (hr : Irred r)
    (hd : 1 < finrank k V) :
    10 ≤ finrank k V ∨ (finrank k V = 6 ∧ StandardModel r A.subtype 1) := by
  by_cases hh : 10 ≤ finrank k V
  · exact Or.inl hh
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank k V)
  obtain ⟨u,hu,he⟩ := alternating_columns r (lt_of_not_ge hh)
  have ha : EvenAction A.subtype (1 : A →* k) := fun g hg => ⟨⟨g,hg⟩,rfl,rfl⟩
  have hs := he.standard ha hr hd hu
  exact Or.inr ⟨hs.dimension,hs⟩

end JM

end Septic.Price

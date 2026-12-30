import Septic.TorusCocycleRoots

/-! Записка 57. §5. Из нерасщепления над замкнутым полем получается нетривиальный класс со значениями в A₇. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x : Label → Ω} {K : IntermediateField k Ω} {d : ℕ}

theorem ClosedAt.oriented [CharZero Ω] (hc : ClosedAt K d) (hd : 1 ≤ d)
    (hi : Function.Injective x) (hk : unorderedField k x ≤ K) :
    (orientation 7).base k x ≤ K :=
  hc.contains hk (u:=[1]) (by simpa using hd) (.cons (orientation_move k hi) (.nil _))

theorem nonsplit_character [CharZero Ω] (hi : Function.Injective x)
    (he : (orientation 7).base k x ≤ K) (hn : ¬ ∀ i, x i ∈ K) :
    FiniteCharacter K Ω A7 := by
  let L := generated K x
  let z := inside K x
  have hh : unorderedField k x ≤ K :=
    (show unorderedField k x ≤ (orientation 7).base k x from le_sup_left).trans he
  obtain ⟨hd,hg,π,hπ⟩ := ordered_above hh hi
  let ρ := π.codRestrict A7 (fun g =>
    even_permutation he hi z (fun _ => rfl) g _ (hπ g))
  refine ⟨L,hd,hg,ρ,?_⟩
  by_contra! h
  apply hn
  intro i
  apply (point_fixed (K:=K) (z i)).mpr
  intro g
  have hu : π g = 1 := congrArg Subtype.val (h g)
  exact (hπ g i).trans (congrArg z (show π g i = i by rw [hu];rfl))

theorem closed_character [CharZero Ω] (hi : Function.Injective x) (hd : 1 ≤ d)
    (hn : ¬ SplitsAt (unorderedField k x) x d) :
    FiniteCharacter (closure (unorderedField k x) d) Ω A7 :=
  nonsplit_character hi ((closed _ d).oriented hd hi (Bounded.refl _ d).inside)
    (mt splitsAt_iff.mpr hn)

end Septic.Torus

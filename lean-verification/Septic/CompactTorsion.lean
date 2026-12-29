import Septic.TorsionLifts
import Septic.InfiniteHalves
import Mathlib.Topology.Compactness.Compact

/-! Записка 49, §7. Из совместимости каждого конечного уровня
с полной группой получается один подъём перестановки,
фиксирующий всё кручение порядка степени двойки. -/
namespace Septic.Deformation.Action
variable {G A : Type*} [Group G] [AddCommGroup A] [TopologicalSpace G] [CompactSpace G]

theorem compact_lift (a : Action G A) (π : G →* A7) (hπ : Function.Surjective π)
    (h₂ : Finite {P : A // P+P = 0}) (hc : Nat.card {P : A // P+P = 0} ≤ 4)
    (ha : ∀ P, IsClosed {g : G | a.act g P = P}) (g : A7)
    (hg : IsClosed {s : G | π s = g}) :
    ∃ σ : G, π σ = g ∧ ∀ P, TwoPrimary P → a.act σ P = P := by
  let S (n : ℕ) := {s : G | π s = g} ∩ (a.level (n+1) : Set G)
  have hs (n : ℕ) : S (n+1) ⊆ S n := fun _ h => ⟨h.1,a.antitone (Nat.le_succ _) h.2⟩
  have hn (n : ℕ) : (S n).Nonempty := by
    obtain ⟨s,h,h'⟩ : g ∈ (a.level (n+1)).map π :=
      (a.all_levels π hπ h₂ hc n).symm ▸ Subgroup.mem_top g
    exact ⟨s,h',h⟩
  have ht (n : ℕ) : IsClosed (S n) := by
    apply hg.inter
    have he : (a.level (n+1) : Set G) =
        ⋂ P : A, ⋂ (_ : (2^(n+1) : ℕ) • P = 0), {s : G | a.act s P = P} := by
      ext s
      simp only [Set.mem_iInter,Set.mem_setOf_eq]
      rfl
    rw [he]
    exact isClosed_iInter fun P => isClosed_iInter fun _ => ha P
  obtain ⟨σ,hσ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hs hn (ht 0).isCompact ht
  have hh := Set.mem_iInter.mp hσ
  refine ⟨σ,(hh 0).1,?_⟩
  rintro P ⟨n,hP⟩
  exact a.antitone (Nat.le_succ n) (hh n).2 P hP

end Septic.Deformation.Action

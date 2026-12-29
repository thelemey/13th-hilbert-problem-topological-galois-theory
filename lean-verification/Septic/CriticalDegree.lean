import Septic.GaloisLists
import Septic.DataOrbit

/-! Записка 51. Первые оценки (7) для полной орбиты, с улучшением в обычном случае. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}
open Descent
variable {G : Frame F} {r : F}
variable {K : Type} [Field K] [Algebra K F]

namespace Estimates
variable [CharZero F] [CharZero K] [IsAlgClosed F] [Algebra.IsAlgebraic K F]
    (H : Estimates F X i) (h : Descends K F X)
    (hs : RegularFour s) (hl : Located X i (supportFour B s))
include h hs hl

theorem degree_bound :
    FiniteDimensional K (criticalField K B) ∧ finrank K (criticalField K B) ≤ H.N := by
  obtain ⟨hf,he⟩ := data_degree (H.orbit_in h hs hl)
  exact ⟨hf,he.trans H.size⟩

theorem degree_ordinary (hn : ¬ special F ⊆ supportFour B s) :
    finrank K (criticalField K B) ≤ 3 * H.V.card.choose 4 := by
  have he := (data_degree (H.orbit_ordinary h hs hl hn)).2.trans H.ordinary_size
  rw [Set.ncard_eq_toFinset_card _ H.even_fin] at he
  exact he

theorem ordinary_exclusion (hn : ¬ special F ⊆ supportFour B s)
    (hlow : 90 ≤ finrank K (criticalField K B)) :
    7 ≤ H.V.card ∧ 2 ∣ finrank F⟮X i⟯ M ∧
      3 * (finrank F⟮X i⟯ M : ℤ) ≤ 4 * (gapGenus F M : ℤ)-4 :=
  H.seven_even (hlow.trans (H.degree_ordinary h hs hl hn))

end Estimates

end Septic.Parameters

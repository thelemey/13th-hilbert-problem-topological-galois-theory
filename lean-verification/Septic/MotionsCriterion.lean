import Septic.MotionsNecessary
import Septic.MotionsFullStage

/-! Записка 61. Следствие §7. Два эквивалентных критерия разрешимости, только со степенями 4 и 5. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

def AffineFourFive (k : Type) [Field k] [Algebra k Ω] (a b c : Ω) (x : Label → Ω)
    (i j : Label) : Prop :=
  ∃ E : IntermediateField k Ω, FullStage (septicField k a b c x) E ∧
    ∃ P : E[X], (P.natDegree = 4 ∨ P.natDegree = 5) ∧ affRank k (labels x P) i j ≤ 2

theorem criterion (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) {i j : Label} (hij : i ≠ j) :
    let S := SolvableByTower (orientedBase k a b c x) (septicField k a b c x)
    (S ↔ FourFive k a b c x) ∧ (S ↔ AffineFourFive k a b c x i j) := by
  intro S
  have ha : FourFive k a b c x → AffineFourFive k a b c x i j := by
    rintro ⟨E,s,P,hp,hr⟩
    exact ⟨E,s,P,hp,(aff_le _ _ _ _).trans hr⟩
  have hs : AffineFourFive k a b c x i j → S := by
    rintro ⟨E,s,P,hp,hr⟩
    exact (on_full_stage hi hx ht s (P:=P) (by omega) (by omega) hij).2.2 hr
  have hn := necessary hi hx ht
  exact ⟨⟨hn,hs ∘ ha⟩,⟨ha ∘ hn,hs⟩⟩

end Septic.Motions

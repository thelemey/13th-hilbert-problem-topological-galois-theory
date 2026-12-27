import Septic.ShiftTower
import Septic.GenericSeptic

/-! Записка 41, лемма 2, вместе с критерием записки 39.
Для конкретной септики достаточно сдвигов на a, b или c. -/
namespace Septic
open IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

def orientedParameters (k : Type) [Field k] [Algebra k Ω] (a b c : Ω)
    (x : Label → Ω) (i : Fin 3) : orientedBase k a b c x :=
  ⟨![a,b,c] i,coeff_le_oriented k a b c x (subset_adjoin k _ (Set.mem_range_self i))⟩

theorem oriented_basis (h : AlgebraicIndependent k ![a,b,c])
    (ht : Algebra.trdeg k Ω = 3) (x : Label → Ω) :
    IsTranscendenceBasis k (orientedParameters k a b c x) := by
  let K := orientedBase k a b c x
  have hi : AlgebraicIndependent k (orientedParameters k a b c x) :=
    AlgebraicIndependent.of_comp K.val h
  exact hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [oriented_trdeg h ht x])

theorem septic_three_shifts [IsAlgClosed k] [CharZero Ω] [IsAlgClosed Ω]
    (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (u : Triple) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L ↔ ∃ (E : IntermediateField k Ω) (t : Tower K E),
      E ⊓ L.restrictScalars k = K ∧ ∃ i : Fin 3, ShiftAt L E (labelIn K x) u
        (inclusion t.le (orientedParameters k a b c x i)) := by
  intro K L
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group h hx ht
  have hi : Function.Injective (labelIn K x) := fun _ _ he => hx.inj (congrArg L.val he)
  exact tower_iff_three_shifts ρ (labelIn K x) hρ hi (oriented_basis h ht x) u

end Septic

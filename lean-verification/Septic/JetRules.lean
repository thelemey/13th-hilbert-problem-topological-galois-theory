import Septic.JetGenerator

/-! Записка 40, §5. Инвариант струй, одинаковый для всех образующих
из аффинного кольца, постоянен на произвольно заданных разделённых струях.
В частности, можно брать значение в Prop, проверяющее равенство нулю. -/
namespace Septic
open Module IntermediateField

variable {E A R S : Type} [Field E] [Field A] [Algebra E A] [FiniteDimensional E A]
    [CommRing R] [Finite S] (m : S → Ideal R) [∀ s, (m s).IsMaximal]
    (hm : Function.Injective m) (r : S → ℕ)

def SeparatedJets (y : ∀ s, Fin 7 → Jet (m s) (r s)) : Prop :=
  ∃ s, Function.Injective (residue (m s) (r s) ∘ y s)

noncomputable def substituteJets (x : ∀ s, Fin 7 → Jet (m s) (r s))
    (a : Fin 7 → R) (s : S) (i : Fin 7) :=
  ∑ j : Fin 7, Ideal.Quotient.mk (m s ^ (r s + 1)) (a j) * x s i ^ j.val

include hm in
theorem jet_rule {V : Sort*} (f : R →+* E) (hf : Function.Injective f)
    (ha : finrank E A = 7) {z : A} (hz : z ∉ (⊥ : IntermediateField E A))
    (x : ∀ s, Fin 7 → Jet (m s) (r s))
    (hx : ∀ s, Function.Injective (residue (m s) (r s) ∘ x s))
    (I : (∀ s, Fin 7 → Jet (m s) (r s)) → V)
    (hi : ∀ a : Fin 7 → R, (minpoly E (∑ j : Fin 7, f (a j) • z^j.val)).natDegree = 7 →
      SeparatedJets m r (substituteJets m r x a) → I (substituteJets m r x a) = I x)
    {y : ∀ s, Fin 7 → Jet (m s) (r s)} (hy : SeparatedJets m r y) :
    I y = I x := by
  obtain ⟨a,he,_,hd⟩ := jet_generator m hm r f hf ha hz x y hx hy
  have hh : substituteJets m r x a = y := funext fun s => funext (he s)
  rw [← hh]
  exact hi a hd (hh.symm ▸ hy)

end Septic

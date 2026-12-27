import Septic.JetRing

/-! Записка 40, предложение 5. Произвольные конечные струи над
аффинным кольцом R. Порядок может быть различным в разных точках. -/
namespace Septic
open Ideal
open scoped Function

variable {R S : Type} [CommRing R] [Finite S] (m : S → Ideal R)
    [∀ s, (m s).IsMaximal] (hm : Function.Injective m) (r : S → ℕ)

include hm

theorem jet_lift (a : ∀ s, Jet (m s) (r s)) :
    ∃ b : R, ∀ s, Ideal.Quotient.mk (m s ^ (r s + 1)) b = a s := by
  let J := fun s => m s ^ (r s + 1)
  have hc : Pairwise (IsCoprime on J) := by
    intro i j h
    exact (Ideal.isCoprime_of_isMaximal (hm.ne h)).pow
  obtain ⟨z,hz⟩ := Ideal.quotientInfToPiQuotient_surj hc a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨b,congrFun hz⟩

theorem jet_simultaneous {n : ℕ} (x y : ∀ s, Fin n → Jet (m s) (r s))
    (hx : ∀ s, Function.Injective (residue (m s) (r s) ∘ x s)) :
    ∃ a : Fin n → R, ∀ s i, ∑ j : Fin n,
      Ideal.Quotient.mk (m s ^ (r s + 1)) (a j) * x s i ^ j.val = y s i := by
  choose v hv using fun s => jet_interpolation (m s) (r s) (x s) (y s) (hx s)
  choose a ha using fun j => jet_lift m hm r (fun s => v s j)
  refine ⟨a,fun s i => ?_⟩
  simp only [ha,hv]

end Septic

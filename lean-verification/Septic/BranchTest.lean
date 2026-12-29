import Septic.BranchVariation
import Septic.BranchOrders

/-! Записка 51. Формула (5) непосредственно из квадратности отношений значений дроби. -/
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

def SquareRatios (Z : Label → M) : Prop := ∀ i, IsSquare (Z i / Z 0)

theorem SquareRatios.parity {Z : Label → M} (h : SquareRatios Z) (hz : ∀ i, Z i ≠ 0)
    (v : Valuation M ℤᵐ⁰) (i : Label) :
    2 ∣ placeOrder v (Z i) ↔ 2 ∣ placeOrder v (Z 0) := by
  obtain ⟨z,he⟩ := h i
  have hn : z ≠ 0 := fun hh => div_ne_zero (hz i) (hz 0) (by rw [he,hh,zero_mul])
  have hu := congrArg (placeOrder v) he
  rw [order_div _ (hz i) (hz 0),order_mul _ hn hn] at hu
  omega

theorem RegularFour.parity [CharZero F] (h : RegularFour s) (hx : ∀ i, Transcendental F (X i))
    (hr : SquareRatios (branchVal B s ∘ X)) : SameParity X (supportFour B s) := by
  intro v hv i j hi
  have hn (l) : (branchVal B s ∘ X) l ≠ 0 := h.nonzero _ (hx l)
  have he (l) : OddAt (X l) (supportFour B s) v ↔
      ¬ 2 ∣ placeOrder v ((branchVal B s ∘ X) 0) :=
    (h.odd B hv (hx l)).trans (not_congr (hr.parity hn v l))
  exact (he j).mpr ((he i).mp hi)

theorem regular_of_trans (ht : Transcendental k s) : RegularFour s :=
  ⟨fun he => ht (he.symm ▸ isAlgebraic_zero),fun he => ht (he.symm ▸ isAlgebraic_one),
    fun he => ht (he.symm ▸ isAlgebraic_one.neg)⟩

theorem branch_test [CharZero F] (ht : Transcendental k s)
    (hx : ∀ i, Transcendental F (X i)) (h : Hamilton X) (hp : ∏ i, X i = -1)
    (hr : SquareRatios (branchVal B s ∘ X)) (i : Label) :
    (supportFour B s).card = 4 ∧ Located X i (supportFour B s) := by
  have hs := regular_of_trans ht
  exact ⟨hs.card B,locate hx h hp (hs.card B).le (hs.varies ht B) (hs.parity hx hr) i⟩

end Septic.Parameters

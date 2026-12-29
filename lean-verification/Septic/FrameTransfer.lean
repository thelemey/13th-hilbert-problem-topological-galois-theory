import Septic.FrameDistance
import Septic.SquareTriangle
import Septic.ContactTransfer

/-! Записка 51. Передача оценок через квадрат и две постоянные проективные замены. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}

structure SquareLink (v : Valuation M ℤᵐ⁰) (x y t : Label → M) : Prop where
  dist : ∀ i j, i ≠ j → contact v y i j = contact v x i j
  inj : ∀ i j, i ≠ j → y i ^ 2 ≠ y j ^ 2
  above : ∀ i j, i ≠ j → contact v t i j ≤ diagonalOrder v (y i ^ 2) (y j ^ 2)
  nonzero : ∀ i, 1 < v (x i) → y i ≠ 0
  pole : ∀ i, 1 < v (x i) → y i ≠ 0 → placeOrder v (y i) = 0 ∨
    |placeOrder v (y i)| = poleOrder v (x i)

theorem SquareLink.transfer (h : SquareLink v x y t) (ht : Ultra v) (h2 : v 2 = 1) :
    Transfer v x t := by
  intro e n i j l he m hm
  have ha := (h.dist i j he.hij).trans he.pair
  have hb := (h.dist i l he.hil).trans he.left
  have hc := (h.dist j l he.hjl).trans he.right
  have hd := (hm.common i j he.hij he.hi he.hj).symm.le.trans (h.above i j he.hij)
  have hf := (hm.common i l he.hil he.hi he.hl).symm.le.trans (h.above i l he.hil)
  have hh := split_three ht (h.inj i j he.hij) (h.inj i l he.hil) (h.inj j l he.hjl)
    ha hb hc hd hf
  refine ⟨hh,fun hn r hr => ?_⟩
  have hn' : 0 < n := by omega
  have hi := he.pole
  have hix : 1 < v (x i) := by
    by_contra! hz
    have hu := order_nonneg _ hz
    unfold poleOrder at hi
    omega
  have hiy := h.nonzero i hix
  have hz := (h.pole i hix hiy).resolve_left
    (split_top ht h2 hiy (h.inj i j he.hij) ha (hn.trans_le hd) hn')
  have hir : i ≠ r := fun eq => by subst r;omega
  have he' : diagonalOrder v (y i) (y r) = poleOrder v (x r) :=
    (h.dist i r hir).trans (unequal_poles (by omega))
  have hs := split_small ht h2 hiy (h.inj i r hir) (he'.trans_lt (by omega))
  rw [he'] at hs
  exact (h.above i r hir).trans hs

end Septic.Parameters

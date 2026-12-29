import Septic.QuadraticRamified
import Septic.ContactTransfer

/-! Записка 51. Локальная оценка для произвольной дроби степени два. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
variable {k : Type} [Field k] [Algebra k M]
namespace DegreeTwo
variable {R : DegreeTwo M}

theorem Matches.transfer (h : R.Matches x t) (hv : Good v R) : Transfer v x t := by
  intro e n i j l he m hm
  rcases le_or_gt m n with hn|hn
  · have hh := he.nonneg
    exact ⟨by omega,fun he => (he.not_ge hn).elim⟩
  have hh (a b) (hab : a ≠ b) (ha : a ≠ e) (hb : b ≠ e) :=
    (hm.common a b hab ha hb).symm.le.trans (h.contact_le hv hab)
  have h₁ := hh i j he.hij he.hi he.hj
  have h₂ := hh i l he.hil he.hi he.hl
  have h₃ := hh j l he.hjl he.hj he.hl
  have hu : diagonalOrder v (x i) (x j) = n := he.pair
  have hw : diagonalOrder v (x i) (x l) = n := he.left
  have hj := pole_lower v (x j) (x i) ((diagonal_symm _ _ _).trans hu) he.pole
  have hl := pole_lower v (x l) (x i) ((diagonal_symm _ _ _).trans hw) he.pole
  have ha := vanish_A hv (h.nonzero he.hij) (h.nonzero he.hil) (h.nonzero he.hjl)
    he.pole.ge hj hl hu hw he.right hn h₁ h₂ h₃
  refine ⟨upper hv ha (h.nonzero he.hij) (h.nonzero he.hil)
    (left_ne_zero_of_mul (h.nonzero he.hjl)) he.pole hj hl hu hw he.right h₁ h₂,?_⟩
  intro _ s hs
  have hi := he.pole
  have hh' : i ≠ s := fun he => by subst s;omega
  have hr : poleOrder v (x s) < poleOrder v (x i) := by omega
  have hz := h.contact_le hv hh'
  unfold contact at hz ⊢
  rw [unequal_poles hr,smaller hv ha hr] at hz
  omega


end DegreeTwo

end Septic.Parameters

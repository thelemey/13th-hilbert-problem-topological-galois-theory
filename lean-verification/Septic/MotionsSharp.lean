import Septic.MotionsTheoremOne
import Septic.MotionsRealize

/-! Записка 61. §6. Достижение минимума обычного и аффинного рангов одним многочленом. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {i j : Fin n} {y : Fin n → M}
variable [CharZero M]

theorem Family.sharp (h : Family k n m f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) {d : ℕ} (hd : 0 < d) (hl : d < n) :
    ∃ P : M[X], P.natDegree = d ∧ rank k (values x P) = min m (n-1-d) ∧
      (∃ i j, values x P i = 0 ∧ values x P j = 1) ∧
      ∀ i j, values x P j ≠ values x P i → affRank k (values x P) i j = min m (n-1-d) := by
  obtain ⟨P,hp,ht,he⟩ := realize k hi hd hl
  have hh : 0 < P.natDegree := hp.symm ▸ hd
  have hb := h.lower hi hx hh
  rw [hp] at hb
  have hu := le_min (h.rank_le (values x P)) ht
  refine ⟨P,hp,le_antisymm hu hb,he,?_⟩
  intro i j hj
  have ha := h.theorem_one hi hx hh hj
  rw [hp] at ha
  exact le_antisymm (ha.2.1.trans hu) ha.1

end Septic.Motions

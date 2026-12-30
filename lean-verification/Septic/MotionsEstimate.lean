import Septic.MotionsNormalize
import Septic.MotionsQuotient

/-! Записка 61. §§3,8. Единый подсчёт размерности для полиномиальной и рациональной подстановок. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {i j : Fin n} {y : Fin n → M}

noncomputable abbrev directions (k : Type) [Field k] [Algebra k M] (y : Fin n → M) :=
  LinearMap.ker (velocities k y)

theorem Family.estimate [CharZero M] (h : Family k n m f)
    {d : ℕ} (L : directions k y →ₗ[M] M[X])
    (hd : ∀ u, (L u).natDegree ≤ m+d) (hv : ∀ u, f ∣ L u)
    (hi : Function.Injective L) :
    min m (n-1-d) ≤ rank k y ∧ rank k y ≤ m := by
  have he := quotient_bound h.monic.ne_zero h.degree hd hv hi
  have hl := lost h.basis y
  change rank k y + Module.finrank M (directions k y) = m at hl
  omega

theorem Family.rank_le [CharZero M] (h : Family k n m f) (y : Fin n → M) :
    rank k y ≤ m := by
  have hl := lost h.basis y
  omega

end Septic.Motions

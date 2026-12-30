import Septic.MotionsFixedRoots
import Septic.DiscriminantProduct

/-! Записка 61. §5. Квадрат определителя совпадает с произведением по парам и неподвижен вместе с коэффициентами. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}

theorem squareDelta_product (x : Fin n → M) : squareDelta x = pairProduct x := by
  simp only [squareDelta,Matrix.det_vandermonde,← Finset.prod_pow,pairProduct]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  ring

theorem fixed_squareDelta [CharZero M] {y : Fin n → M} (hd : diff D (factorPoly y) = 0) :
    D (squareDelta y) = 0 := by
  rw [squareDelta_product]
  apply stationary_product
  intro i
  apply fixed_of_diff (monic_prod_X_sub_C y Finset.univ).ne_zero hd
  rw [IsRoot,eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [eval_sub,eval_X,eval_C,sub_self]

end Septic.Motions

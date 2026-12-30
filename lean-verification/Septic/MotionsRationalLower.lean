import Septic.MotionsRationalFlow
import Septic.MotionsRationalKernel
import Septic.MotionsEstimate

/-! Записка 61. §8. Подсчёт размерности для дроби, в том числе при нулевых знаменателях в отдельных метках. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}

noncomputable def ratio (x : Fin n → M) (P Q : M[X]) (i : Fin n) :=
  values x P i / values x Q i

noncomputable def rationalMotion (k : Type) [Field k] [Algebra k M] (f : M[X])
    (x : Fin n → M) (P Q : M[X]) : directions k (ratio x P Q) →ₗ[M] M[X] :=
  (rationalFlow k n f P Q).comp (directions k (ratio x P Q)).subtype

theorem Family.rational_lower [CharZero M] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hn : n.Prime) (hs : Distinct P Q) (hc : IsCoprime P Q)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) (hd : d < n) :
    min m (n-1-2*d) ≤ rank k (ratio x P Q) := by
  apply And.left (b:=rank k (ratio x P Q) ≤ m)
  apply h.estimate (d:=2*d) (rationalMotion k f x P Q)
  · exact fun E => h.rational_bound E.val hp hq
  · intro E
    apply h.rational_divides (D:=E.val) (P:=P) (Q:=Q) hi hx
    exact fun i => congrFun (LinearMap.mem_ker.mp E.property) i
  apply (injective_iff_map_eq_zero _).mpr
  intro E he
  apply Subtype.ext
  exact h.rational_kernel (D:=E.val) hn hs hc (hp.trans_lt hd) (hq.trans_lt hd)
    (sub_eq_zero.mp he)

end Septic.Motions

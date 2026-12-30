import Septic.MotionsPullback
import Septic.MotionsTheoremTwo

/-! Записка 61. §8. Взаимная простота после предварительной замены переменной и сохранение проективной оценки. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}
variable {a b c e : M} {i j l : Fin n}

theorem pull_coprime (hc : IsCoprime P Q) (hd : max P.natDegree Q.natDegree = d)
    (ht : 0 < d) (hi : IsCoprime R L) :
    IsCoprime (pull d P R L) (pull d Q R L) := by
  let Ω := AlgebraicClosure M
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed M Ω _ _).mpr
  intro z
  have hh := max_le_iff.mp hd.le
  by_cases hz : aeval z L = 0
  · have hn := (aeval_ne_zero_of_isCoprime hi z).resolve_right (not_not.mpr hz)
    rw [pull_infinite _ _ _ hz,pull_infinite _ _ _ hz]
    have hm (A : M[X]) (ha : A.natDegree = d) : algebraMap M Ω (A.coeff d) * (aeval z R)^d ≠ 0 := by
      apply mul_ne_zero _ (pow_ne_zero d hn)
      apply (_root_.map_ne_zero _).mpr
      rw [← ha,coeff_natDegree,leadingCoeff_ne_zero]
      exact ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
    exact (show P.natDegree = d ∨ Q.natDegree = d by omega).imp (hm P) (hm Q)
  rw [pull_finite hh.1 z hz,pull_finite hh.2 z hz]
  exact (aeval_ne_zero_of_isCoprime hc _).imp (mul_ne_zero (pow_ne_zero d hz))
    (mul_ne_zero (pow_ne_zero d hz))

theorem input_coprime (hd : a*e-b*c ≠ 0) :
    IsCoprime (combine a b X 1) (combine c e X 1) :=
  combine_coprime (isCoprime_one_right) hd

theorem input_degree (a b : M) : (combine a b X 1).natDegree ≤ 1 :=
  combine_degree a b natDegree_X.le (by rw [natDegree_one];decide)

theorem Family.precompose [CharZero M] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0) (hn : n.Prime)
    (hc : IsCoprime P Q) (hd : max P.natDegree Q.natDegree = d)
    (ht : 0 < d) (hl : d < n) (hm : a*e-b*c ≠ 0) :
    let A := combine a b X 1
    let B := combine c e X 1
    let U := pull d P A B
    let V := pull d Q A B
    Frame x U V i j l →
    min m (n-1-2*d) ≤ rank k (ratios x U V i j l) ∧ min m (n-1-2*d) ≤ projRank k x U V := by
  intro A B U V ha
  exact h.theorem_two hi hx hn (pull_coprime hc hd ht (input_coprime hm))
    (pull_degree d P (input_degree _ _) (input_degree _ _))
    (pull_degree d Q (input_degree _ _) (input_degree _ _)) hl ha

end Septic.Motions

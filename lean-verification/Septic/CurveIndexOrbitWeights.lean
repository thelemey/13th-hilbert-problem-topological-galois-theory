import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Algebraic.Integral

/-! Записка 04. §4. Алгебраическая независимость двух взвешенных коэффициентов. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {k M R : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]
    {j : ℕ} {a b c : R} {s : M}

def twoCoeffs (a b : R) : Unit ⊕ Unit → R :=
  Sum.elim (fun _ => a) (fun _ => b)

theorem switch_coeffs (h : AlgebraicIndependent k (twoCoeffs a b)) :
    AlgebraicIndependent k (twoCoeffs b a) := by
  convert h.comp (Equiv.sumComm Unit Unit) (Equiv.sumComm Unit Unit).injective using 1
  funext i
  cases i <;> rfl

theorem independent_constant {p : M[X]} (hs : Transcendental k s) (hp : Transcendental M p) :
    AlgebraicIndependent k (twoCoeffs (C s) p) := by
  have ha : AlgebraicIndependent k (fun _ : Unit => s) :=
    algebraicIndependent_unique_type_iff.mpr hs
  have hb : AlgebraicIndependent M (fun _ : Unit => p) :=
    algebraicIndependent_unique_type_iff.mpr hp
  exact switch_coeffs (ha.sumElim_comp hb)

theorem independent_weights [IsDomain R] (h : AlgebraicIndependent k (twoCoeffs c b))
    (hb : b ≠ 0) (e : (-b)^(7-j)*c = -(a^7)) :
    AlgebraicIndependent k (twoCoeffs a b) := by
  obtain ⟨hb',hc⟩ := AlgebraicIndependent.sumElim_iff.mp h
  refine AlgebraicIndependent.sumElim_iff.mpr ⟨hb',?_⟩
  let A := Algebra.adjoin k (Set.range (fun _ : Unit => b))
  have h₀ : IsAlgebraic A b := isAlgebraic_algebraMap (A:=R)
    (⟨b,Algebra.subset_adjoin ⟨(),rfl⟩⟩ : A)
  apply algebraicIndependent_unique_type_iff.mpr
  intro ha
  have hh : IsAlgebraic A ((-b)^(7-j)*c) := by
    rw [e]
    exact (ha.pow 7).neg
  exact hc.transcendental () (IsAlgebraic.of_mul
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hb))) (h₀.neg.pow _) hh)

end Septic.CurveIndex

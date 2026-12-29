import Septic.FixedCurve
import Septic.OneVariableSlice
import Septic.CurveChoice

/-! Записка 51. Алгебраичность корней над композитом поля коэффициентов и поля правой конфигурации. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
open IntermediateField
variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {u : Label → M}

theorem SquareData.algebraic [CharZero M] [IsAlgClosed M] (H : SquareData D x y t)
    (hh : Hamilton x) (hp : ∏ i, x i = -1) (i : Label) :
    IsAlgebraic (↥(D ⊔ crossField k t)) (x i) := by
  let J := D ⊔ crossField k t
  by_contra hn
  obtain ⟨U,hu,ht,he⟩ := one_variable (k:=J) hn
  let E := U.restrictScalars k
  letI : IsAlgClosed E := hu
  have hj : J ≤ E := fun a ha => U.algebraMap_mem (⟨a,ha⟩ : J)
  exact ht (H.slice (E:=E) (le_sup_left.trans hj) (le_sup_right.trans hj) he hh hp i)

theorem SquareData.rank [CharZero M] [IsAlgClosed M] (H : SquareData D x y t)
    (hh : Hamilton x) (hp : ∏ i, x i = -1) (hx : crossRank k x = 3)
    (hm : Algebra.trdeg k M = 3) : Algebra.trdeg k (↥(D ⊔ crossField k t)) = 3 := by
  let J := D ⊔ crossField k t
  let B := (algebraicClosure J M).restrictScalars k
  have he (i) : x i ∈ B := mem_algebraicClosure_iff.mpr (H.algebraic hh hp i)
  have hl : crossField k x ≤ B := by
    refine adjoin_le_iff.mpr ?_
    rintro z ⟨i,rfl⟩
    exact B.div_mem (B.mul_mem (B.sub_mem (he _) (he _)) (B.sub_mem (he _) (he _)))
      (B.mul_mem (B.sub_mem (he _) (he _)) (B.sub_mem (he _) (he _)))
  have hb : Algebra.trdeg k B = Algebra.trdeg k J := Curve.closure_dimension k
  have ht : crossRank k x ≤ Algebra.trdeg k B :=
    trdeg_le_of_injective (inclusion hl) (inclusion hl).injective
  rw [hx,hb] at ht
  exact le_antisymm ((trdeg_le_of_injective J.val J.val.injective).trans hm.le) ht

open Polynomial in
theorem product_minus_one (h : RootLabels a b c x) : ∏ i, x i = -1 := by
  have he := congrArg (Polynomial.eval 0) (septic_product h)
  simp [sevenPolynomial,pointsPolynomial,eval_prod,septic] at he
  have hu : ∏ i, -x i = (-1:M)^7 * ∏ i, x i := by
    simp only [show ∀ i, -x i = (-1:M)*x i from fun i => (neg_one_mul _).symm,
      prod_mul_distrib,prod_const,card_univ,show Fintype.card Label = 7 by decide]
  rw [hu] at he
  norm_num at he
  exact neg_eq_iff_eq_neg.mp he

end Septic.Parameters

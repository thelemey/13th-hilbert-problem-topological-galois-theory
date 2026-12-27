import Septic.DoubleShift
import Mathlib.Data.Finset.SymmDiff

/-! Записка 43, §§6–7. Все квадратносвободные произведения
радикалов линейно независимы над исходным полем. -/
namespace Septic
open Module Finset
open scoped symmDiff

variable {ι F M : Type} [Field F] [Field M] [Algebra F M] {a : ι → F}

theorem IndependentSquares.distinct (h : IndependentSquares a)
    (s t : Finset ι) (hne : s ≠ t) :
    ¬ IsSquare ((∏ i ∈ s, a i) * (∏ i ∈ t, a i)) := by
  classical
  intro he
  have hd : Disjoint (s ∆ t) (s ∩ t) := by
    rw [disjoint_left]
    intro i hi hj
    rw [mem_symmDiff] at hi
    rw [mem_inter] at hj
    tauto
  have hu : (s ∆ t) ∪ (s ∩ t) = s ∪ t := by
    ext i
    simp only [mem_union,mem_symmDiff,mem_inter]
    tauto
  rw [← prod_union_inter,← hu,prod_union hd,mul_assoc] at he
  exact h _ (symmDiff_nonempty.mpr hne) (remove_square_factor (h.nonzero _) he)

noncomputable def radicalProducts (x : ι → M) (s : Finset ι) := ∏ i ∈ s, x i

theorem radical_products_independent [CharZero F] [FiniteDimensional F M]
    (h : IndependentSquares a) {x : ι → M} (hx : ∀ i, x i ^ 2 = algebraMap F M (a i)) :
    LinearIndependent F (radicalProducts x) := by
  refine radical_independent (a := fun s : Finset ι => ∏ i ∈ s, a i) ?_ h.nonzero h.distinct
  intro s
  rw [radicalProducts,← prod_mul_distrib,map_prod]
  exact prod_congr rfl fun i _ => (pow_two (x i)).symm.trans (hx i)

theorem radical_finrank_lower [CharZero F] [FiniteDimensional F M] [Fintype ι]
    (h : IndependentSquares a) {x : ι → M} (hx : ∀ i, x i ^ 2 = algebraMap F M (a i)) :
    2 ^ Fintype.card ι ≤ finrank F M := by
  simpa only [Fintype.card_finset] using (radical_products_independent h hx).fintype_card_le_finrank

end Septic

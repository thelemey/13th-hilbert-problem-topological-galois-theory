import Septic.MotionsIncidence
import Septic.MotionsParameterBase
import Septic.FiniteGeneration

/-! Записка 61. §6. Конечность поля координат точки общего сечения над полем матрицы. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField
open scoped Classical IntermediateField
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z w : I → M} {H : J → MvPolynomial I k} {j : J}
open Cardinal

noncomputable def cutBase (k : Type) [Field k] [Algebra k M] (A : I × J → M) :=
  adjoin k (Set.range A)

noncomputable def cutPoint (k : Type) [Field k] [Algebra k M] (A : I × J → M) (z : I → M) :=
  adjoin (cutBase k A) (Set.range z)

omit [Fintype I] in
theorem Incident.field_eq (h : Incident H A z) (hj : aeval z (H j) ≠ 0) :
    (cutPoint k A z).restrictScalars k = adjoin k (Set.range (exchangeColumn A j z)) := by
  rw [cutPoint,restrictScalars_adjoin_eq_sup]
  apply le_antisymm
  · apply sup_le
    · exact adjoin_le_iff.mpr (by rintro _ ⟨p,rfl⟩; exact h.in_field hj p)
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin _ _ ⟨(i,j),by simp [exchangeColumn]⟩
  apply adjoin_le_iff.mpr
  rintro _ ⟨p,rfl⟩
  unfold exchangeColumn
  split
  · exact (le_sup_right : adjoin k (Set.range z) ≤ cutBase k A ⊔ _) (subset_adjoin _ _ (Set.mem_range_self _))
  exact (le_sup_left : cutBase k A ≤ _ ⊔ adjoin k (Set.range z)) (subset_adjoin _ _ (Set.mem_range_self _))

theorem Incident.finite (h : Incident H A z) (hj : aeval z (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) : FiniteDimensional (cutBase k A) (cutPoint k A z) := by
  let L := cutBase k A
  let N := cutPoint k A z
  have ht : Algebra.trdeg k (N.restrictScalars k) = #(I × J) := by
    rw [show N = cutPoint k A z from rfl,h.field_eq hj,independent_trdeg (h.exchange hj hi)]
  change Algebra.trdeg k N = _ at ht
  have hb : Algebra.trdeg k L = #(I × J) := independent_trdeg hi
  letI : Algebra.IsAlgebraic L N := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have hh := add_le_add (le_refl (Algebra.trdeg k L)) (Cardinal.one_le_iff_ne_zero.mpr hn)
    rw [trdeg_add_eq,ht,hb,Cardinal.mk_fintype] at hh
    exact Nat.not_succ_le_self (Fintype.card (I × J)) (by exact_mod_cast hh)
  exact finite_of_fg_of_isAlgebraic (top_fg (fg_adjoin_of_finite (Set.finite_range z)))

end Septic.Motions

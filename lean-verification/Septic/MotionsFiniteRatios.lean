import Septic.MotionsQuotientField
import Septic.AlgebraicTransport

/-! Записка 61. §6. Конечность над полем отношений координат после произвольного расширения констант. -/
namespace Septic.Motions
open Module Finset Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e m : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))} {f : L[X]}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
    {x : Fin n → L} {z : Fin d → M} {l b : Fin n} {p : T}
variable {K : Type} [Field K] [Algebra k K] [Algebra K M] [IsScalarTower k K M]

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 800000 in
theorem QuotientModel.finite_ratios [Infinite k] [CharZero M] [IsAlgClosed M]
    (K : Type) [Field K] [Algebra k K] [Algebra K M] [IsScalarTower k K M]
    (h : QuotientModel G i e T B) {y : Fin n → M} (hy : y b ≠ y l)
    (hp : orbitValues T y p ≠ 0) :
    let D := adjoin K (Set.range (orbitRatios y p))
    FiniteDimensional D (adjoin D (Set.range (normed y l b))) := by
  intro D
  let R := orbitField y p
  let E := adjoin R (Set.range (normed y l b))
  haveI : FiniteDimensional R E := finite_of_finrank_pos (h.degree hy hp).1
  letI : Algebra.IsAlgebraic R E := Algebra.IsAlgebraic.of_finite R E
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨j,rfl⟩
  let a : E := ⟨normed y l b j,subset_adjoin R _ (Set.mem_range_self j)⟩
  have ha : IsAlgebraic R (normed y l b j) :=
    ((Algebra.IsAlgebraic.isAlgebraic (R:=R) a).isIntegral.map E.val).isAlgebraic
  apply IsAlgebraic.isIntegral
  refine algebraic_adjoin_of (E:=k) (s:=Set.range (orbitRatios y p)) ?_ ?_ ha
  · intro c
    rw [IsScalarTower.algebraMap_apply k K M]
    exact algebraic_mem_of (D.algebraMap_mem _)
  exact fun _ hx => algebraic_mem_of (subset_adjoin K _ hx)

theorem QuotientModel.image_lower [Infinite k] [CharZero M] [IsAlgClosed M]
    (h : QuotientModel G i e T B) {y : Fin n → M} (hy : y b ≠ y l)
    (hp : orbitValues T y p ≠ 0) :
    (affRank K y l b : Cardinal) ≤ Algebra.trdeg K (adjoin K (Set.range (orbitRatios y p))) := by
  let D := adjoin K (Set.range (orbitRatios y p))
  let E := adjoin D (Set.range (normed y l b))
  letI : FiniteDimensional D E := h.finite_ratios K hy hp
  have hi : adjoin K (Set.range (normed y l b)) ≤ E.restrictScalars K := by
    unfold E
    rw [restrictScalars_adjoin_eq_sup]
    exact le_sup_right
  rw [affRank,cast_rank,finite_trdeg D E]
  exact trdeg_le_of_injective (inclusion hi) (inclusion hi).injective

end Septic.Motions

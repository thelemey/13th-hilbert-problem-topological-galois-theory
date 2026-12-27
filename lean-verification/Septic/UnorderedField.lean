import Septic.NewtonThree
import Septic.AlgebraicTransport

/-! Записка 44, §9. Забывание нумерации у конечного списка
элементов по коэффициентам одного монического многочлена. -/
namespace Septic
open Polynomial Finset IntermediateField
variable {ι Ω F : Type} [Fintype ι] [Field Ω] [Field F] [Algebra F Ω] {y : ι → Ω}

noncomputable abbrev unorderedField (F : Type) [Field F] [Algebra F Ω] (y : ι → Ω) :=
  adjoin F (Set.range (pointsPolynomial univ y).coeff)

theorem points_map {K : Type} [Field K] (σ : Ω →+* K) (y : ι → Ω) :
    (pointsPolynomial univ y).map σ = pointsPolynomial univ (σ ∘ y) := by
  simp [pointsPolynomial,Polynomial.map_prod]

theorem points_coeff_mem {D : IntermediateField F Ω} (h : ∀ i, y i ∈ D) (n : ℕ) :
    (pointsPolynomial univ y).coeff n ∈ D := by
  let z : ι → D := fun i => ⟨y i,h i⟩
  have he : (pointsPolynomial univ z).map (algebraMap D Ω) = pointsPolynomial univ y :=
    points_map _ z
  rw [← he,coeff_map]
  exact ((pointsPolynomial univ z).coeff n).property

theorem unordered_algebraic (F : Type) [Field F] [Algebra F Ω] (y : ι → Ω) (i : ι) :
    IsAlgebraic (unorderedField F y) (y i) := by
  let D := unorderedField F y
  let P := pointsPolynomial univ y
  have hl : P ∈ lifts (algebraMap D Ω) := (lifts_iff_coeff_lifts _).mpr
    (fun n => ⟨⟨P.coeff n,subset_adjoin F _ (Set.mem_range_self n)⟩,rfl⟩)
  obtain ⟨p,hp⟩ := (lifts_iff_set_range _).mp hl
  refine ⟨p,fun he => (monic_prod_X_sub_C y univ).ne_zero ?_,?_⟩
  · change P = 0
    rw [← hp,he,Polynomial.map_zero]
  · change aeval (y i) p = 0
    rw [aeval_def,eval₂_eq_eval_map,hp]
    unfold P pointsPolynomial
    rw [eval_prod]
    exact Finset.prod_eq_zero (mem_univ i) (by simp)

theorem points_invariant (σ : Ω →+* Ω) (e : Equiv.Perm ι) (h : ∀ i, σ (y i) = y (e i))
    (n : ℕ) : σ ((pointsPolynomial univ y).coeff n) = (pointsPolynomial univ y).coeff n := by
  have he : (pointsPolynomial univ y).map σ = pointsPolynomial univ y := by
    rw [points_map]
    exact (Fintype.prod_equiv e _ _ (fun i => by simp [h]))
  rw [← coeff_map,he]

end Septic

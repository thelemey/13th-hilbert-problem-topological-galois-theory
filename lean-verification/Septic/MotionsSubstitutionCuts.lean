import Septic.MotionsSubstitutionField
import Septic.MotionsQuotientCuts

/-! Записка 61. §6. Непустота и конечность общего сечения в пространстве многочленов подстановки. -/
namespace Septic.Motions
open Finset Polynomial
open scoped Classical
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
variable {x : Fin n → L} {v : Fin (d+1) → M} {z : Fin d → M}

open IntermediateField

def cutPolynomials (x : Fin n → L) (A : Fin d × T → M) : Set M[X] :=
  {P | P.Monic ∧ P.natDegree = d+1 ∧ P.coeff 0 = 0 ∧
    ∀ j, ∑ p : T, A (j,p) * orbitValues T (values (algebraMap L M ∘ x) P) p = 0}

omit [Algebra k L] [IsScalarTower k L M] in
theorem cutPolynomials_eq (x : Fin n → L) (A : Fin d × T → M) :
    cutPolynomials x A =
      (fun z : Fin d → M => planePoly (Fin.cons 1 z)) ''
        {z : Fin d → M | PlaneCut (powerPlane d x) A (Fin.cons 1 z)} := by
  ext P
  constructor
  · rintro ⟨hm,hd,h0,h⟩
    obtain ⟨z,rfl⟩ := planePoly_exists hm hd h0
    simp only [planePoly_values] at h
    exact ⟨z,h,rfl⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨hm,hd,h0⟩ := planePoly_monic z
  exact ⟨hm,hd,h0,by simp only [planePoly_values];exact hz⟩

theorem QuotientModel.substitutions [Infinite k] [IsAlgClosed M]
    (h : QuotientModel G i e T B) (hx : Function.Injective x) (hd : d+1 < n)
    (hi : AlgebraicIndependent L A) :
    (cutPolynomials x A).Nonempty ∧ (cutPolynomials x A).Finite ∧
    ∀ P ∈ cutPolynomials x A, FiniteDimensional (cutBase L A)
      (adjoin (cutBase L A) (Set.range P.coeff)) := by
  rw [cutPolynomials_eq]
  obtain ⟨hn,hf,_,he⟩ := h.plane_cut (powerPlane_independent hx hd) hi
  refine ⟨hn.image _,hf.image _,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [planePoly_field]
  exact (he z hz).2

theorem QuotientModel.full_degree [Infinite k]
    (h : QuotientModel G i e T B) (hx : Function.Injective x) (hd : d+1 < n)
    (hi : AlgebraicIndependent L A) (hv : v ≠ 0)
    (hc : PlaneCut (powerPlane d x) A v) : (planePoly v).natDegree = d+1 := by
  have hn := (planeCut_iff _ |>.mp hc).no_infinity hv
    (h.plane_free (powerPlane_independent hx hd)) (h.plane_degree _) hi
  apply natDegree_eq_of_le_of_coeff_ne_zero (planePoly_degree _)
  have he : (planePoly v).coeff (d+1) = v 0 := by simpa using planePoly_coeff v 0
  exact he.trans_ne hn

end Septic.Motions

import Septic.MotionsSubstitutionPlane

/-! Записка 61. §6. Поле коэффициентов и единственность монического представителя на карте. -/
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

theorem planePoly_field (L : Type) [Field L] [Algebra L M] (z : Fin d → M) :
    adjoin L (Set.range (planePoly (Fin.cons 1 z)).coeff) = adjoin L (Set.range z) := by
  let v : Fin (d+1) → M := Fin.cons 1 z
  let F := adjoin L (Set.range z)
  have hv (l : Fin (d+1)) : v l ∈ F := by
    cases l using Fin.cases with
    | zero => simp [v]
    | succ i => simpa [v] using (show z i ∈ F from subset_adjoin _ _ (Set.mem_range_self i))
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨l,rfl⟩
    change (planePoly v).coeff l ∈ F
    rw [planePoly,finset_sum_coeff]
    apply F.sum_mem
    intro j _
    rw [coeff_monomial]
    split
    · exact hv j
    exact F.zero_mem
  apply adjoin_le_iff.mpr
  rintro _ ⟨l,rfl⟩
  apply subset_adjoin
  exact ⟨_,(planePoly_coeff v l.succ).trans (by simp [v])⟩

theorem planePoly_injective :
    Function.Injective (fun z : Fin d → M => planePoly (Fin.cons 1 z)) := by
  intro z w he
  funext l
  have hh := congrArg (fun P : M[X] => P.coeff (l.succ.rev.val+1)) he
  simpa only [planePoly_coeff,Fin.cons_succ] using hh

theorem planePoly_exists {P : M[X]} (hm : P.Monic) (hd : P.natDegree = d+1)
    (hc : P.coeff 0 = 0) : ∃ z : Fin d → M, planePoly (Fin.cons 1 z) = P := by
  let v (l : Fin (d+1)) := P.coeff (l.rev.val+1)
  have h0 : v 0 = 1 := by simpa [v,hd] using hm.coeff_natDegree
  refine ⟨Fin.tail v,?_⟩
  rw [← h0,Fin.cons_self_tail]
  ext l
  cases l with
  | zero => rw [hc,planePoly_constant]
  | succ l =>
    by_cases hl : l < d+1
    · let j : Fin (d+1) := ⟨l,hl⟩
      simpa only [v,Fin.rev_rev] using planePoly_coeff v j.rev
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (planePoly_degree v) (by omega)),
      coeff_eq_zero_of_natDegree_lt (by omega)]

end Septic.Motions

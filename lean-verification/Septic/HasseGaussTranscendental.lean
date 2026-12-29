import Septic.HasseGaussPolynomial

/-! Записка 55. §6. Остаток алгебраического элемента алгебраичен над полем вычетов базы даже при произвольном ранге нормирования. -/
namespace Septic.HasseWitt
open Finset IsLocalRing
variable {K M k : Type} [Field K] [Field M] [Field k] [Algebra K M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {ι : Type} [Fintype ι] {u : ι → M} {z : ι → Resid V}
open IntermediateField Module Polynomial
open scoped IntermediateField
variable {x : M} {t : Resid V} (h : BaseResidue K k V)
    (hx : Reduces V x t) (ht : Transcendental k t)

include h hx

theorem BaseResidue.transcendental (ht : Transcendental k t) : Transcendental K x := by
  rintro ⟨p,hp,he⟩
  let n := p.natDegree + 1
  let f (i : Fin n) := p.coeff i.val
  have hh : aeval x p = ∑ i : Fin n, f i • x^i.val := by
    rw [aeval_eq_sum_range' (show p.natDegree < n from Nat.lt_succ_self _),
      ← Fin.sum_univ_eq_sum_range]
  have hi := h.independent (u:=fun j : Fin n => x^j.val)
    (fun j => hx.pow j.val) (powers_independent ht n)
  exact (leadingCoeff_ne_zero.mpr hp) (Fintype.linearIndependent_iff.mp hi f
    (hh.symm.trans he) ⟨p.natDegree,Nat.lt_succ_self _⟩)

theorem BaseResidue.algebraic (ha : IsAlgebraic K x) : IsAlgebraic k t := by
  by_contra ht
  exact h.transcendental hx ht ha

omit hx in
theorem BaseResidue.alg_base {F : Type} [Field F] [Algebra K F] [Algebra F M]
    [IsScalarTower K F M] [Algebra.IsAlgebraic K F] {w : F}
    (hw : Reduces V (algebraMap F M w) t) : IsAlgebraic k t :=
  h.algebraic hw ((Algebra.IsAlgebraic.isAlgebraic (R:=K) w).algHom
    (IsScalarTower.toAlgHom K F M))

end Septic.HasseWitt

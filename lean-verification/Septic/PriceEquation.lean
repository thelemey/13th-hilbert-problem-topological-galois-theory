import Septic.PricePrincipal

/-! Записка 58. §2. Определяющее уравнение над полем кривой. -/
namespace Septic.Price
open MvPolynomial IntermediateField Module
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {n : ℕ} {x : Fin n → M}

open Cardinal

theorem range_trdeg {D : Type} [Field D] [Algebra D M]
    [Algebra.IsAlgebraic (adjoin D (Set.range x)) M] :
    Algebra.trdeg D (aeval x : MvPolynomial (Fin n) D →ₐ[D] M).range = Algebra.trdeg D M := by
  rw [← Algebra.adjoin_range_eq_range_aeval]
  let R := Algebra.adjoin D (Set.range x)
  letI : Algebra.IsAlgebraic R M := ⟨fun z => IntermediateField.isAlgebraic_adjoin_iff.mp
    (Algebra.IsAlgebraic.isAlgebraic (R:=adjoin D (Set.range x)) z)⟩
  rw [← trdeg_add_eq D R (A:=M),trdeg_eq_zero (R:=R),add_zero]

theorem equation (hi : AlgebraicIndependent k x) (ht : Algebra.trdeg k U = 1)
    [Algebra.IsAlgebraic (adjoin k (Set.range x)) M] :
    ∃ p : MvPolynomial (Fin n) U, Prime p ∧ ∀ q, aeval x q = 0 ↔ p ∣ q := by
  let f : MvPolynomial (Fin n) U →ₐ[U] M := aeval x
  have he : Algebra.trdeg k M = n := by
    rw [← range_trdeg (D:=k) (x:=x),← Algebra.adjoin_range_eq_range_aeval,
      ← hi.aevalEquiv.trdeg_eq,MvPolynomial.trdeg_of_isDomain]
    simp
  let V := adjoin U (Set.range x)
  have hl : adjoin k (Set.range x) ≤ V.restrictScalars k := by
    rw [show V = adjoin U (Set.range x) from rfl,restrictScalars_adjoin_eq_sup]
    exact le_sup_right
  letI : Algebra.IsAlgebraic V M := ⟨fun z =>
    IsAlgebraic.tower_top_of_subalgebra_le (A:=(adjoin k (Set.range x)).toSubalgebra)
      (B:=(V.restrictScalars k).toSubalgebra) hl
      (Algebra.IsAlgebraic.isAlgebraic (R:=adjoin k (Set.range x)) z)⟩
  have h₁ : Algebra.trdeg U (MvPolynomial (Fin n) U) = n := by
    rw [MvPolynomial.trdeg_of_isDomain];simp
  have h₂ : Algebra.trdeg U f.range + 1 = Algebra.trdeg U (MvPolynomial (Fin n) U) := by
    rw [h₁,← he,← trdeg_add_eq k U (A:=M),ht,add_comm]
    exact congrArg (1 + ·) (range_trdeg (D:=U) (x:=x))
  obtain ⟨p,hp,hq⟩ := principal_kernel f.rangeRestrict f.rangeRestrict_surjective
    (h₁.trans_lt (nat_lt_aleph0 _)) h₂
  exact ⟨p,hp,fun q => (show f q = 0 ↔ f.rangeRestrict q = 0 from
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩).trans (hq q)⟩

end Septic.Price

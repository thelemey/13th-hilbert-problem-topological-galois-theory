import Septic.CostConeBase
import Septic.CostLift

/-! Записка 60. §4. Конечность над оставшимися коэффициентами, их независимость и точная размерность каждой компоненты. -/
namespace Septic.Cost
open MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ}
variable {P : Ideal (RootRing k (m+r))}

theorem finite_from_range {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A R] [Algebra B R] [Module.Finite A R]
    (h : ∀ a : A, ∃ b : B, algebraMap B R b = algebraMap A R a) :
    Module.Finite B R := by
  obtain ⟨S,hS,he⟩ := Submodule.fg_def.mp (Module.finite_def.mp (inferInstance : Module.Finite A R))
  refine Module.finite_def.mpr (Submodule.fg_def.mpr ⟨S,hS,eq_top_iff.mpr ?_⟩)
  intro x hx'
  clear hx'
  have hx : x ∈ Submodule.span A S := by rw [he];trivial
  induction hx using Submodule.span_induction with
  | mem _ h => exact Submodule.subset_span h
  | zero => exact zero_mem _
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul a y _ hy =>
    obtain ⟨b,hb⟩ := h a
    rw [Algebra.smul_def,← hb,← Algebra.smul_def]
    exact Submodule.smul_mem _ b hy

theorem finite_cone (hp : coneIdeal k m r ≤ P) :
    letI := (tailMap P).toAlgebra
    Module.Finite (RootRing k r) (RootRing k (m+r) ⧸ P) := by
  letI := (tailMap P).toAlgebra
  letI := vieta_finite k (m+r)
  letI : Module.Finite (SymRing k (m+r)) (RootRing k (m+r) ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (SymRing k (m+r)) P).toLinearMap
      (Ideal.Quotient.mkₐ_surjective (SymRing k (m+r)) P)
  exact finite_from_range (A:=SymRing k (m+r)) (fun a => ⟨_,tail_covers hp a⟩)

theorem cone_dimension (hp : P ∈ (coneIdeal k m r).minimalPrimes) :
    AlgebraicIndependent k (lastCoeffs P) ∧ Algebra.trdeg k (RootRing k (m+r) ⧸ P) = r := by
  haveI : P.IsPrime := hp.1.1
  let Q := RootRing k (m+r) ⧸ P
  letI : Algebra (RootRing k r) Q := (tailMap P).toAlgebra
  letI : IsScalarTower k (RootRing k r) Q :=
    IsScalarTower.of_algebraMap_eq fun a => ((tailMap P).commutes a).symm
  letI : FaithfulSMul (RootRing k r) Q :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (tail_injective hp)
  letI : Module.Finite (RootRing k r) Q := finite_cone hp.1.2
  have he := trdeg_add_eq k (RootRing k r) (A:=Q)
  rw [trdeg_eq_zero (R:=RootRing k r),add_zero,MvPolynomial.trdeg_of_isDomain] at he
  exact ⟨tail_injective hp,by simpa only [Cardinal.mk_fin,Cardinal.lift_natCast] using he.symm⟩

end Septic.Cost

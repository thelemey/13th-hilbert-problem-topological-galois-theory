import Septic.TorusDenominators
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Adjoin.FG

/-! Записка 57. §2. Нормальность координатного кольца и отождествление поля частных. -/
namespace Septic.Torus
open Finset MvPolynomial
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
noncomputable section
open scoped nonZeroDivisors

theorem normal_torus (hi : AlgebraicIndependent k x) : IsIntegrallyClosed (torus k x) := by
  letI := (polyToRing k x).toAlgebra
  letI : IsLocalization (denominators k n) (torus k x) := torus_localization hi
  exact isIntegrallyClosed_of_isLocalization _ _ (denominators_ne k n)

theorem noetherian_torus (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) :
    IsNoetherianRing (torus k x) := by
  apply isNoetherianRing_of_fg
  exact Subalgebra.fg_def.mpr ⟨_,(Set.finite_range x).union
    (Set.finite_range (fun i => (x i)⁻¹)),rfl⟩

def toField (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) :
    torus k x →ₐ[k] generated k x :=
  (torus k x).val.codRestrict (generated k x).toSubalgebra (fun z => torus_in_field k x z.property)

theorem torus_fraction (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) :
    letI := (toField k x).toAlgebra
    IsFractionRing (torus k x) (generated k x) := by
  letI := (toField k x).toAlgebra
  letI : FaithfulSMul (torus k x) (generated k x) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (fun _ _ he =>
      Subtype.ext (congrArg (fun u : generated k x => u.val) he))
  apply IsFractionRing.of_field
  intro z
  obtain ⟨P,Q,he⟩ := (IntermediateField.mem_adjoin_range_iff k x _).mp z.property
  refine ⟨polyToRing k x P,polyToRing k x Q,Subtype.ext ?_⟩
  change z.val = (polyToRing k x P).val / (polyToRing k x Q).val
  rwa [coe_polyToRing,coe_polyToRing]

end

end Septic.Torus

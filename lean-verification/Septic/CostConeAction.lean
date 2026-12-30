import Septic.CostDomination
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-! Записка 60. §4. Морфизм от корней к коэффициентам конечен и сохраняет доминирование всех компонент прообраза. -/
namespace Septic.Cost
open MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ}

abbrev RootRing (k : Type) [Field k] (n : ℕ) := MvPolynomial (Fin n) k
abbrev SymRing (k : Type) [Field k] (n : ℕ) := symmetricSubalgebra (Fin n) k

noncomputable def permuteVariables (k : Type) [Field k] (n : ℕ) :
    MulSemiringAction (Equiv.Perm (Fin n)) (RootRing k n) where
  smul g x := rename g x
  one_smul x := show rename id x = x by rw [rename_id];rfl
  mul_smul g h x := (rename_rename h g x).symm
  smul_zero g := map_zero (rename g)
  smul_one g := map_one (rename g)
  smul_add g x y := map_add (rename g) x y
  smul_mul g x y := map_mul (rename g) x y

attribute [local instance] permuteVariables

local instance : Algebra.IsInvariant (SymRing k n) (RootRing k n) (Equiv.Perm (Fin n)) where
  isInvariant p h := ⟨⟨p,h⟩,rfl⟩

local instance : SMulCommClass (Equiv.Perm (Fin n)) (SymRing k n) (RootRing k n) where
  smul_comm g a x := by
    change rename g (a.val * x) = a.val * rename g x
    rw [map_mul,show rename g a.val = a.val from a.property g]

theorem vieta_finite (k : Type) [Field k] (n : ℕ) :
    Module.Finite (SymRing k n) (RootRing k n) := by
  letI := Algebra.IsInvariant.isIntegral (SymRing k n) (RootRing k n) (Equiv.Perm (Fin n))
  letI := Algebra.FiniteType.of_restrictScalars_finiteType k (SymRing k n) (RootRing k n)
  exact Algebra.IsIntegral.finite

theorem vieta_dominates (J : Ideal (SymRing k n)) [J.IsPrime] {P : Ideal (RootRing k n)}
    (hp : P ∈ (Ideal.map (algebraMap (SymRing k n) (RootRing k n)) J).minimalPrimes) :
    P.under (SymRing k n) = J :=
  dominates (A:=SymRing k n) (R:=RootRing k n) (Equiv.Perm (Fin n)) (by intro a b h; exact Subtype.ext (show a.val = b.val from h)) J hp

end Septic.Cost

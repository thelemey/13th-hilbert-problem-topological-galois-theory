import Septic.DifferentialCriterion
import Septic.WedgeExpansion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Derivation.Lie

/-! Записки 39–42. Дифференциалы базиса трансцендентности образуют
базис Ω¹. Двойственные координатные дифференцирования коммутируют. -/
namespace Septic
open Module IntermediateField
open scoped KaehlerDifferential

variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {n : ℕ} {x : Fin n → M} (hx : IsTranscendenceBasis k x)
    {d : Fin n → Derivation k M M} (hd : ∀ i j, d j (x i) = if i = j then 1 else 0)

include hx

theorem derivation_zero_of_basis (D : Derivation k M M) (hD : ∀ i, D (x i) = 0) : D = 0 := by
  let F := adjoin k (Set.range x)
  letI : Algebra.IsAlgebraic F M := hx.isAlgebraic_field
  have he : ∀ z ∈ F, D z = 0 := zero_on_generated D (by rintro _ ⟨i,rfl⟩; exact hD i)
  apply Derivation.ext
  intro z
  exact zero_on_algebraic (overConstants D F he) (Algebra.IsAlgebraic.isAlgebraic z)

include hd in
theorem partials_commute (i j : Fin n) (z : M) : d i (d j z) = d j (d i z) := by
  have hh : ⁅d i,d j⁆ = 0 := by
    apply derivation_zero_of_basis hx
    intro a
    simp only [Derivation.commutator_apply,hd,apply_ite,Derivation.map_one_eq_zero,map_zero,
      ite_self,sub_self]
  rw [← sub_eq_zero,← Derivation.commutator_apply,hh,Derivation.zero_apply]

theorem differentials_span :
    Submodule.span M (Set.range (KaehlerDifferential.D k M ∘ x)) = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro f hf
  rw [Submodule.mem_bot]
  apply Derivation.liftKaehlerDifferential_unique
  change f.compDer (KaehlerDifferential.D k M) = 0
  apply derivation_zero_of_basis hx
  intro i
  exact (Submodule.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span ⟨i,rfl⟩)

theorem differential_basis :
    ∃ b : Basis (Fin n) M Ω[M⁄k], ⇑b = KaehlerDifferential.D k M ∘ x := by
  have hi : LinearIndependent M (KaehlerDifferential.D k M ∘ x) := by
    by_contra hn
    exact (wedge_ne_iff_independent k x).mpr hx.1
      ((exteriorPower.ιMulti M n).map_linearDependent _ hn)
  exact ⟨Basis.mk hi (differentials_span hx).ge,Basis.coe_mk _ _⟩

end Septic

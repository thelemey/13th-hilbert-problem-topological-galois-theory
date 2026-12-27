import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Записки 14, 16, 27, 28, 29. Конечная часть произвольного линейного
действия. Никаких предположений о геометрическом происхождении действия. -/
namespace Septic
open MulAction

variable (G : Type*) [Group G] {V : Type*} [AddCommGroup V] [DistribMulAction G V]

theorem finiteOrbit_iff (v : V) :
    (orbit G v).Finite ↔ (stabilizer G v).FiniteIndex := by
  rw [← Set.finite_coe_iff, Subgroup.finiteIndex_iff_finite_quotient]
  exact (orbitEquivQuotientStabilizer G v).finite_iff

theorem finiteOrbit_of_fixed {H : Subgroup G} (h : H.FiniteIndex) {v : V}
    (hv : ∀ g ∈ H, g • v = v) : (orbit G v).Finite := by
  apply (finiteOrbit_iff G v).mpr
  exact Subgroup.finiteIndex_of_le (H := H) fun g hg => mem_stabilizer_iff.mpr (hv g hg)

variable (k : Type*) [Field k] [Module k V] [SMulCommClass G k V]

/-- V_fin as a vector subspace, even for an infinite group. -/
def finitePart : Submodule k V where
  carrier := {v | (orbit G v).Finite}
  zero_mem' := finiteOrbit_of_fixed G (H := ⊤) inferInstance fun g _ => smul_zero g
  add_mem' := by
    intro x y hx hy
    haveI := (finiteOrbit_iff G x).mp hx
    haveI := (finiteOrbit_iff G y).mp hy
    apply finiteOrbit_of_fixed G (H := stabilizer G x ⊓ stabilizer G y) inferInstance
    intro g hg
    rw [smul_add, mem_stabilizer_iff.mp hg.1, mem_stabilizer_iff.mp hg.2]
  smul_mem' := by
    intro a x hx
    apply finiteOrbit_of_fixed G ((finiteOrbit_iff G x).mp hx)
    intro g hg
    rw [smul_comm g a, mem_stabilizer_iff.mp hg]

/-- One normal subgroup of finite index realizes the entire finite part,
including the case of the zero space. -/
theorem finitePart_eq_fixed [FiniteDimensional k V] :
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧
      ∀ v : V, v ∈ finitePart G k ↔ ∀ g ∈ H, g • v = v := by
  let W : Submodule k V := finitePart G k
  let b := Module.finBasis k W
  let U := ⨅ i, stabilizer G (b i : V)
  haveI : U.FiniteIndex := Subgroup.finiteIndex_iInf fun i =>
    (finiteOrbit_iff G (b i : V)).mp (b i).property
  refine ⟨U.normalCore, inferInstance, inferInstance, fun v => ⟨?_, ?_⟩⟩
  · intro hv g hg
    have h : (⟨v,hv⟩ : W) ∈ Submodule.span k (Set.range b) := by
      rw [b.span_eq]
      trivial
    refine Submodule.span_induction (p := fun (w : W) _ => g • (w : V) = (w : V)) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨i,rfl⟩
      exact mem_stabilizer_iff.mp ((iInf_le _ i : U ≤ stabilizer G (b i : V))
        (U.normalCore_le hg))
    · exact smul_zero g
    · intro x y _ _ hx hy
      rw [Submodule.coe_add, smul_add, hx, hy]
    · intro a x _ hx
      rw [Submodule.coe_smul_of_tower, smul_comm g a, hx]
  · exact finiteOrbit_of_fixed G (H := U.normalCore) inferInstance

end Septic

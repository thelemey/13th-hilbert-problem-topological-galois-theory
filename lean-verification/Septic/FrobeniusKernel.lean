import Septic.FrobeniusCanonical
import Septic.GenusForms
import Septic.LineTransport

/-! Записка 54. §6. Голоморфные формы, ядро Картье и устойчивость при автоморфизмах поля. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}
open KaehlerDifferential Ninety
open scoped KaehlerDifferential
variable {ω η : Ω[R⁄k]}
variable (h : CurveField k R)

noncomputable def holomorphicSpace (k R : Type) [Field k] [Field R] [Algebra k R] :
    Submodule k Ω[R⁄k] where
  carrier := {a | Holomorphic a}
  zero_mem' d := by rw [map_zero]; exact (regularSpace d).zero_mem
  add_mem' ha hb d := by
    rw [map_add]
    exact (regularSpace d).add_mem (ha d) (hb d)
  smul_mem' c ω hw d := by
    rw [← IsScalarTower.algebraMap_smul R c ω,map_smul,IsScalarTower.algebraMap_smul]
    exact (regularSpace d).smul_mem c (hw d)

noncomputable def kernelSpace (k R : Type) [Field k] [Field R] [Algebra k R] :
    Submodule k Ω[R⁄k] :=
  holomorphicSpace k R ⊓ LinearMap.range (D k R).toLinearMap

omit [CharP R 17] [IsAlgClosed k] in
theorem kernel_mem : ω ∈ kernelSpace k R ↔ Holomorphic ω ∧ Exact ω := Iff.rfl

include h

theorem kernel_iff : ω ∈ kernelSpace k R ↔ Holomorphic ω ∧ Cartier h ω = 0 := by
  rw [kernel_mem, Cartier.kernel]

theorem Holomorphic.action (hw : Holomorphic ω) (σ : R ≃ₐ[k] R) :
    Holomorphic (Monodromy.action σ ω) := by
  intro δ v hv
  let w := v.comap σ.toRingEquiv.toRingHom
  have hw' : CurvePlace k w := Parameters.line_pull (τ:=RingEquiv.refl k)
    (σ:=σ.toRingEquiv) σ.commutes hv
  let t := localParameter w
  have ht : t ∉ pBase k R := uniformizer_outside k hw'.parameter
  obtain ⟨d,hd⟩ := normalized_derivation h ht
  have he : w (d.liftKaehlerDifferential ω) ≤ w (d t) := hw d w hw'
  rw [hd,map_one] at he
  change v (δ.liftKaehlerDifferential (Monodromy.push σ.toAlgHom ω)) ≤ _
  rw [normalized_evaluation h hd ω,Monodromy.push_pure,map_smul,
    Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul]
  exact val_mul_bound he (local_bound h hv hv.parameter δ (x:=σ t) hw'.parameter.small.le)

theorem kernel_stable (σ : R ≃ₐ[k] R) (hw : ω ∈ kernelSpace k R) :
    Monodromy.action σ ω ∈ kernelSpace k R :=
  kernel_mem.mpr ⟨Holomorphic.action h (kernel_mem.mp hw).1 σ,
    (kernel_mem.mp hw).2.push σ.toAlgHom⟩

end Septic.Frobenius

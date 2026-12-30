import Septic.CostOrbit
import Septic.MotionsBaseChangePoint

/-! Записка 04. §7. Продолжение сопряжённости точки до автоморфизма над базой сечения. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open IntermediateField Cost Motions
open scoped Classical IntermediateField
variable {K M : Type} [Field K] [Field M] [Algebra K M] [IsAlgClosed M]

theorem ambient_conjugate {D : IntermediateField K M} [FiniteDimensional K D]
    (f : D →ₐ[K] M) : ∃ σ : M ≃ₐ[K] M, ∀ b : D, σ b.val = f b := by
  let A := algebraicClosure K M
  have hd : D ≤ A := fun a ha => mem_algebraicClosure_iff.mpr
    (((Algebra.IsAlgebraic.isAlgebraic (R:=K) (⟨a,ha⟩ : D)).isIntegral.map D.val).isAlgebraic)
  letI : Algebra D A := (inclusion hd).toAlgebra
  letI : IsScalarTower K D A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsAlgClosure K A := algebraicClosure.isAlgClosure K M
  let φ : D →ₐ[K] A := f.codRestrict A.toSubalgebra (fun b => mem_algebraicClosure_iff.mpr
    (((Algebra.IsAlgebraic.isAlgebraic (R:=K) b).isIntegral.map f).isAlgebraic))
  let ψ := AlgEquiv.ofBijective (φ.liftNormal A) (AlgHom.normal_bijective K A A _)
  obtain ⟨σ,hσ⟩ := ambient_extension A.val ψ
  exact ⟨σ,fun b => (hσ (inclusion hd b)).trans (congrArg A.val (φ.liftNormal_commutes A b))⟩

theorem point_conjugate {I : Type} {x y : I → M}
    [FiniteDimensional K (adjoin K (Set.range x))]
    (f : adjoin K (Set.range x) →ₐ[K] M) (hf : f ∘ innerPoint K x = y) :
    ∃ σ : M ≃ₐ[K] M, σ ∘ x = y := by
  obtain ⟨σ,hσ⟩ := ambient_conjugate f
  exact ⟨σ,funext fun i => (hσ (innerPoint K x i)).trans (congrFun hf i)⟩

end Septic.CurveIndex

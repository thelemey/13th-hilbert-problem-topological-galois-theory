import Septic.QuarticMotionDiscMap
import Septic.QuarticMotionUnbranched

/-! Записка 62. §9. Локальное перечисление точек нормализации в открытой области комплексных координат. -/
namespace Septic.QuarticMotion
open Set Function Metric
open scoped Classical Topology
variable {R M : Type} [CommRing R] [Algebra ℂ R] [Field M] [Algebra R M]
    {U : Set (Fin 3 → ℂ)} {c : ℂ} {χ : (Fin 3 → ℂ) → R →ₐ[ℂ] ℂ}

structure Enumeration (χ : (Fin 3 → ℂ) → R →ₐ[ℂ] ℂ)
    (M : Type) [Field M] [Algebra R M] (z : Fin 3 → ℂ) where
  U : Set (Fin 3 → ℂ)
  openSet : IsOpen U
  center : z ∈ U
  n : ℕ
  value : Fin n → (Fin 3 → ℂ) → integralClosure R M →+* ℂ
  over : ∀ i w, w ∈ U → PointOver (χ w).toRingHom (value i w)
  exhausts : ∀ w ∈ U, ∀ q : integralClosure R M →+* ℂ,
    PointOver (χ w).toRingHom q → ∃! i, value i w = q
  regular : ∀ i a, ∀ w ∈ U, DifferentiableAt ℂ (fun u => value i u a) w

def OffAxes (χ : (Fin 3 → ℂ) → R →ₐ[ℂ] ℂ) (M : Type) [Field M] [Algebra R M]
    (U : Set (Fin 3 → ℂ)) :=
  ∀ z ∈ U, (∀ i, z i ≠ 0) → Nonempty (Enumeration χ M z)

theorem Enumeration.pull {z : punctured} (H : Enumeration χ M (c • z.val))
    (hχ : RegularOnChart χ U) (hc : InChart c U) :
    Nonempty (SheetChart (discMap hχ hc).toRingHom M z) := by
  let V : Set punctured := {w | c • w.val ∈ H.U}
  let s : Fin H.n → V → LiftedPoint (discMap hχ hc).toRingHom M := fun i w =>
    ⟨w.val,H.value i (c • w.val.val),H.over _ _ w.property⟩
  have ho : IsOpen V :=
    H.openSet.preimage ((scaleChart c).continuous.comp continuous_subtype_val)
  refine ⟨⟨V,ho,H.center,H.n,s,fun _ _ => rfl,?_,?_⟩⟩
  · intro y hy
    obtain ⟨i,hi,hu⟩ := H.exhausts _ hy y.value y.over
    refine ⟨i,LiftedPoint.separate rfl (DFunLike.congr_fun hi),?_⟩
    intro j hj
    exact hu j (congrArg LiftedPoint.value hj)
  intro i a
  exact ⟨fun u => H.value i (c • u) a,fun w => (H.regular i a _ w.property).comp _
    (scaleChart c).differentiableAt,fun _ => rfl⟩

end Septic.QuarticMotion

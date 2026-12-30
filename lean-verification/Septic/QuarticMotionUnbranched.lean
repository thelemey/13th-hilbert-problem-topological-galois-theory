import Septic.QuarticMotionLiftedPoint
import Septic.QuarticMotionEvenGraphs

/-! Записка 62. §9. Локальное аналитическое определение отсутствия ветвления. -/
namespace Septic.QuarticMotion
open Set Filter Function Topology
open scoped Classical Topology
variable {R M : Type} [CommRing R] [Field M] [Algebra R M] {α : R →+* boundedAlgebra}

structure SheetChart (α : R →+* boundedAlgebra) (M : Type) [Field M] [Algebra R M]
    (x : punctured) where
  U : Set punctured
  openSet : IsOpen U
  center : x ∈ U
  n : ℕ
  sheet : Fin n → U → LiftedPoint α M
  projects : ∀ i u, (sheet i u).base = u.val
  exhausts : ∀ (y : LiftedPoint α M) (hy : y.base ∈ U), ∃! i, sheet i ⟨y.base,hy⟩ = y
  analytic : ∀ i (a : integralClosure R M), ∃ f : (Fin 3 → ℂ) → ℂ,
    (∀ u : U, DifferentiableAt ℂ f u.val.val) ∧ ∀ u, (sheet i u).value a = f u.val.val

def Unbranched (α : R →+* boundedAlgebra) (M : Type) [Field M] [Algebra R M] :=
  ∀ x : punctured, Nonempty (SheetChart α M x)

theorem SheetChart.continuous {x : punctured} (H : SheetChart α M x) (i : Fin H.n) :
    Continuous (H.sheet i) := by
  apply LiftedPoint.continuous_of_values
  · simp only [H.projects]
    exact continuous_subtype_val
  intro a
  obtain ⟨f,hf,he⟩ := H.analytic i a
  simp only [he]
  apply continuous_iff_continuousAt.mpr
  intro u
  have hc : Continuous (fun v : H.U => v.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (hf u).continuousAt.comp (x:=u) hc.continuousAt

theorem Unbranched.cover (h : Unbranched α M) :
    IsCoveringMap (LiftedPoint.base (α:=α) (M:=M)) ∧
      ∀ x, Finite {y : LiftedPoint α M // y.base = x} := by
  have he (x : punctured) :
      IsEvenlyCovered (LiftedPoint.base (α:=α) (M:=M)) x
        (LiftedPoint.base (α:=α) (M:=M) ⁻¹' {x}) ∧
        Finite {y : LiftedPoint α M // y.base = x} := by
    obtain ⟨H⟩ := h x
    exact even_graphs LiftedPoint.continuous_base H.openSet H.center H.sheet
      H.continuous H.projects H.exhausts
  exact ⟨fun x => (he x).1,fun x => (he x).2⟩

end Septic.QuarticMotion

import Septic.QuarticMotionWholeDegree
import Septic.QuarticMotionBoundedAlgebra

/-! Записка 62. §9. Пространство всех комплексных точек нормализации над произведением проколотых дисков. -/
namespace Septic.QuarticMotion
open Set Filter Function Topology
open scoped Classical Topology
variable {R M : Type} [CommRing R] [Field M] [Algebra R M] {α : R →+* boundedAlgebra}

structure LiftedPoint (α : R →+* boundedAlgebra) (M : Type) [Field M] [Algebra R M] where
  base : punctured
  value : integralClosure R M →+* ℂ
  over : PointOver ((atPoint base).toRingHom.comp α) value

namespace LiftedPoint

def coordinates (y : LiftedPoint α M) : punctured × (integralClosure R M → ℂ) :=
  (y.base,y.value)

theorem separate {y y' : LiftedPoint α M} (h : y.base = y'.base)
    (he : ∀ b, y.value b = y'.value b) : y = y' := by
  have hh : y.value = y'.value := RingHom.ext he
  cases y
  cases y'
  congr

instance : TopologicalSpace (LiftedPoint α M) := TopologicalSpace.induced coordinates inferInstance

theorem inducing : IsInducing (coordinates (α:=α) (M:=M)) := ⟨rfl⟩

instance : T2Space (LiftedPoint α M) := by
  have he : IsEmbedding (coordinates (α:=α) (M:=M)) :=
    ⟨inducing,fun _ _ h => separate (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))⟩
  exact he.t2Space

theorem continuous_base : Continuous (base (α:=α) (M:=M)) :=
  continuous_fst.comp inducing.continuous

theorem continuous_of_values {U : Type} [TopologicalSpace U] {s : U → LiftedPoint α M}
    (hp : Continuous (fun u => (s u).base))
    (he : ∀ a, Continuous (fun u => (s u).value a)) : Continuous s :=
  inducing.continuous_iff.mpr (hp.prodMk (continuous_pi he))

end LiftedPoint

end Septic.QuarticMotion

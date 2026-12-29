import Septic.BuiltJoint
import Septic.OrbitFactor
import Septic.SplitFactors

/-! Записка 49, §7. Геометрические операции в разложении по орбитам. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F B C N M : Type} [Field F] [Field B] [Field C] [Field N] [Field M]
    [Algebra F B] [Algebra F C] [Algebra F N] [Algebra F M]
open ConstantCurve WeierstrassCurve Affine Deformation Density InvariantForm Twist
variable {ι : Type} {W : ι → WeierstrassCurve F}
variable {L K : IntermediateField F M} {X : Family W M} {P : Family W K}
open Cubic Quarter

theorem built_orbit [CharZero F] [CharZero M] [IsAlgClosed F] [IsAlgClosed M] [Fintype ι]
    (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hL : CurveField F L) (hK : CurveField F K) (hl : L ≤ K)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    (hn : ∀ i, NoPointOver (W i) L) (hg : Generates X)
    (h : ∀ i, Point.map K.val (P i) = X i) :
    BuiltFactor F (Pic0 F L × ((i : ι) → (W i).toAffine.Point)) (Pic0 F K) := by
  have hm (i) : Moves F (P i) := by
    apply moves_of_map
    rw [h i]
    apply orbit_moves hf hg
    obtain ⟨p,hp,hp',he⟩ := hw i
    rw [he]
    exact (model_doubles hd hf hp hp').1
  apply built_joint hL hK hd (inclusion hl) K.val hw hm
  intro Y
  obtain ⟨z,hz,he⟩ := kernel_onto hd hf hL hl hw hn hg h Y
  exact ⟨z,hz,fun k => (sample_evaluate P z k).trans (congrFun he k)⟩


def BuiltBlocks (F B C : Type) [Field F] [Field B] [Field C] [Algebra F B] [Algebra F C]
    (p q : F) : Prop :=
  BuiltFactor F (Pic0 F B × ((i : Label ⊕ Label) →
    (models (model p) (model q) i).toAffine.Point)) (Pic0 F C)

theorem BuiltBlocks.blocks {p q : F} (h : BuiltBlocks F B C p q) :
    Factor (Pic0 F B × Block p × Block q) (Pic0 F C) :=
  Factor.blocks (BuiltFactor.factor h)

end Septic.Pic

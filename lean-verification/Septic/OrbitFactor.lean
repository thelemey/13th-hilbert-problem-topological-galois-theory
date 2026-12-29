import Septic.JointFactor

/-! Записка 49, §7. Совместный множитель на группах классов из порождения орбитами. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F B C N M : Type} [Field F] [Field B] [Field C] [Field N] [Field M]
    [Algebra F B] [Algebra F C] [Algebra F N] [Algebra F M]
open ConstantCurve WeierstrassCurve Affine Deformation Density InvariantForm Twist
variable {ι : Type} {W : ι → WeierstrassCurve F}
variable {L K : IntermediateField F M} {X : Family W M} {P : Family W K}
open Cubic Quarter

theorem moves_of_map {V : WeierstrassCurve F} {T : Points V K} (hm : Moves F (Point.map K.val T)) :
    Moves F T := by
  obtain ⟨x,hx,ht⟩ := hm
  cases T with
  | zero => cases hx
  | @some a b ha =>
    change some (K.val a) = some x at hx
    rw [← Option.some.inj hx] at ht
    exact ⟨a,rfl,fun he => ht (he.algHom K.val)⟩

theorem orbit_factor [CharZero F] [CharZero M] [IsAlgClosed F] [IsAlgClosed M] [Fintype ι]
    (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hL : CurveField F L) (hK : CurveField F K) (hl : L ≤ K)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    (hn : ∀ i, NoPointOver (W i) L) (hg : Generates X)
    (h : ∀ i, Point.map K.val (P i) = X i) :
    Factor (Pic0 F L × ((i : ι) → (W i).toAffine.Point)) (Pic0 F K) := by
  have hm (i) : Moves F (P i) := by
    apply moves_of_map
    rw [h i]
    apply orbit_moves hf hg
    obtain ⟨p,hp,hp',he⟩ := hw i
    rw [he]
    exact (model_doubles hd hf hp hp').1
  apply joint_factor hL hK hd (inclusion hl) K.val hw hm
  intro Y
  obtain ⟨z,hz,he⟩ := kernel_onto hd hf hL hl hw hn hg h Y
  exact ⟨z,hz,fun k => (sample_evaluate P z k).trans (congrFun he k)⟩

end Septic.Pic

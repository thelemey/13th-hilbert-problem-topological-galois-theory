import Septic.GenericCycles
import Septic.FiberTrace

/-! Записка 49, §7. Сюръективность на произведение всех групп точек и циклов нижней кривой. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F} {L : IntermediateField F M} {u : M}

variable {K : IntermediateField F M}

noncomputable def evaluate (P : Family W K) : Cycles F K M →+ Family W M :=
  FreeAbelianGroup.lift fun σ i => Point.map σ (P i)

theorem evaluate_conjugate {P : Family W K} {X : Family W M}
    (h : ∀ i, Point.map K.val (P i) = X i) (σ : M →ₐ[F] M) :
    evaluate P (FreeAbelianGroup.of (σ.comp K.val)) = act W σ X := by
  rw [evaluate,FreeAbelianGroup.lift_apply_of]
  funext i
  exact ((Point.map_map K.val σ (P i)).symm.trans (congrArg (Point.map σ) (h i)))

theorem kernel_includes (hl : L ≤ K) {P : Family W K} {X : Family W M}
    (h : ∀ i, Point.map K.val (P i) = X i) :
    SameFiber L X ((push hl).ker.map (evaluate P)) := by
  intro σ τ
  let f := (σ.comp (down τ)).comp K.val
  let g := σ.comp K.val
  have he : f.comp (inclusion hl) = g.comp (inclusion hl) :=
    AlgHom.ext fun t => congrArg σ (τ.commutes t)
  refine ⟨FreeAbelianGroup.of f - FreeAbelianGroup.of g,?_,?_⟩
  · change push hl (FreeAbelianGroup.of f - FreeAbelianGroup.of g) = 0
    rw [map_sub,push,FreeAbelianGroup.map_of_apply,
      FreeAbelianGroup.map_of_apply,he,sub_self]
  rw [map_sub]
  exact congrArg₂ (· - ·) (evaluate_conjugate h _) (evaluate_conjugate h _)

variable [CharZero F] [CharZero M] [IsAlgClosed F] [IsAlgClosed M] [Fintype ι]

theorem kernel_onto (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hL : CurveField F L) (hl : L ≤ K)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    (hn : ∀ i, NoPointOver (W i) L) {X : Family W M} (hg : Generates X)
    {P : Family W K} (h : ∀ i, Point.map K.val (P i) = X i) :
    ∀ Y : Family W M, ∃ z : Cycles F K M, push hl z = 0 ∧ evaluate P z = Y := by
  intro Y
  obtain ⟨n,h₀,he⟩ := (kernel_includes hl h).contains_multiple hd hf hL hn hg
  obtain ⟨Z,hZ⟩ := tuple_divisible hd hf hw h₀ Y
  obtain ⟨z,hz,hz'⟩ := he Z
  exact ⟨z,hz,hz'.trans hZ⟩

theorem cycles_onto (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hL : CurveField F L) (hK : CurveField F K) (hl : L ≤ K)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    (hn : ∀ i, NoPointOver (W i) L) {X : Family W M} (hg : Generates X)
    {P : Family W K} (h : ∀ i, Point.map K.val (P i) = X i)
    (u : Cycles F L M) (Y : Family W M) :
    ∃ z : Cycles F K M, push hl z = u ∧ evaluate P z = Y ∧
      cycleDegree F K M z = cycleDegree F L M u := by
  obtain ⟨z,hz⟩ := push_surjective hL hK hl u
  obtain ⟨t,ht,ht'⟩ := kernel_onto hd hf hL hl hw hn hg h (Y - evaluate P z)
  have he : push hl (t+z) = u := by rw [map_add,ht,hz,zero_add]
  exact ⟨t+z,he,by rw [map_add,ht',sub_add_cancel],by rw [← push_degree hl,he]⟩

end Septic.ConstantCurve

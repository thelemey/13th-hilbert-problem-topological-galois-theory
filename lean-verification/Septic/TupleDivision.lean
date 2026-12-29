import Septic.RelativeForms

/-! Записка 49, §7. Делимость группы точек короткой модели из сопряжённости непостоянных точек. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F} {L : IntermediateField F M} {u : M}

theorem model_divisible [IsAlgClosed M] [CharZero F] [CharZero M]
    (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    {p : F} (hp : p ≠ 0) (hp' : p ≠ 1728) {n : ℕ} (hn : n ≠ 0) (P : Points (model p) M) :
    ∃ Q : Points (model p) M, n • Q = P := by
  obtain ⟨R,hR⟩ := (model_doubles hd hf hp hp').1
  have he (Y : Points (model p) M) (hY : Moves F Y) : ∃ Z : Points (model p) M, n • Z = Y := by
    obtain ⟨σ,hσ⟩ := point_conjugacy hd (model_multiple hd hf hp hp' hR hn) hY
    exact ⟨Point.map σ R,(map_nsmul _ _ _).symm.trans hσ⟩
  by_cases h : Moves F P
  · exact he P h
  obtain ⟨U,hU⟩ := he (R+P) (moves_add hd hf hR h)
  obtain ⟨V,hV⟩ := he R hR
  exact ⟨U-V,by rw [smul_sub,hU,hV,add_sub_cancel_left]⟩

theorem tuple_divisible [IsAlgClosed M] [CharZero F] [CharZero M]
    (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    {n : ℕ} (hn : n ≠ 0) (X : Family W M) :
    ∃ Y : Family W M, n • Y = X := by
  have hh (V : WeierstrassCurve F) (e : ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ V = model p)
      (P : Points V M) : ∃ Q : Points V M, n • Q = P := by
    obtain ⟨p,hp,hp',rfl⟩ := e
    exact model_divisible hd hf hp hp' hn P
  choose Y hY using fun i => hh (W i) (hw i) (X i)
  exact ⟨Y,funext hY⟩

end Septic.ConstantCurve

import Septic.FixedTrace
import Septic.ModelTorsion

/-! Записка 49, §7. Из ненулевого отображения по модулю
постоянных получаем настоящую нечётную пару общих точек. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    {W V : WeierstrassCurve F} {P : Points W M} {Y : Points V M}
    [CharZero F] [CharZero M] {q : F}

theorem ModMap.odd_trace (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hq : q ≠ 0) (hq' : q ≠ 1728) (hp : Moves F P)
    {f : Points W M →+ VariationSpace (model q) M}
    (h : ModMap f) (hn : f ≠ 0) :
    ∃ T : Points (model q) M, Moves F T ∧ OverPoint P T ∧
      ∀ σ : M →ₐ[F] M, Point.map σ P = -P → Point.map σ T = -T := by
  obtain ⟨n,Z,hN,he,hZ,hfix⟩ := h.trace hd hp
  have hm : Moves F Z := by
    obtain ⟨Y,hY⟩ := h.represents P
    have hu : Moves F Y := by
      by_contra ht
      exact hn (h.ext hd hp (hY.symm.trans ((variations_zero hd hf _).mpr ht)))
    by_contra ht
    apply (variations_zero hd hf _).mp _ (model_multiple hd hf hq hq' hu hN)
    rw [map_nsmul,hY,← hZ]
    exact (variations_zero hd hf _).mpr ht
  obtain ⟨τ,hτ⟩ := point_conjugacy hd hp (show Moves F (-P) by simpa [Moves,axis_neg] using hp)
  let A := Z + Point.map τ Z
  have ha : ¬ Moves F A := by
    apply (variations_zero hd hf _).mp
    unfold A
    rw [map_add,he,hτ,map_neg,smul_neg,hZ,add_neg_cancel]
  let T := 2 • Z - A
  refine ⟨T,?_,?_,?_⟩
  · rw [show T = 2 • Z + -A from sub_eq_add_neg ..]
    exact moves_add hd hf (model_multiple hd hf hq hq' hm (by decide))
      (by simpa [Moves,axis_neg] using ha)
  · intro σ hσ
    unfold T
    rw [map_sub,map_nsmul,hfix σ hσ,fixes hf ha]
  · intro σ hσ
    have hu := OverPoint.compare hd hf hp hfix (hσ.trans hτ.symm)
    unfold T
    rw [map_sub,map_nsmul,hu,fixes hf ha]
    unfold A
    abel

end Septic.Deformation

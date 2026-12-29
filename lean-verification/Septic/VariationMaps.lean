import Septic.OrbitTrace

/-! Записка 49, §7. Аддитивные отображения по модулю постоянных
реализуем как отображения со значениями в образе δ. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    {W V : WeierstrassCurve F} {P : Points W M} {Y : Points V M}

structure ModMap (f : Points W M →+ VariationSpace V M) : Prop where
  constant : ∀ P, ¬ Moves F P → f P = 0
  represents : ∀ P, ∃ Y, δ V M Y = f P
  natural : ∀ P Y, δ V M Y = f P → ∀ σ : M →ₐ[F] M, δ V M (Point.map σ Y) = f (Point.map σ P)

variable {f g : Points W M →+ VariationSpace V M}

theorem same_class (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    {A B : Points V M} (h : δ V M A = δ V M B) (σ : M →ₐ[F] M) :
    Point.map σ A - Point.map σ B = A - B := by
  rw [← map_sub]
  exact fixes hf ((variations_zero hd hf _).mp (by rw [map_sub,h,sub_self])) σ

omit [IsAlgClosed M] in
theorem ModMap.sub (h : ModMap f) (h' : ModMap g) : ModMap (f-g) := by
  constructor
  · intro P hp
    rw [AddMonoidHom.sub_apply,h.constant P hp,h'.constant P hp,sub_self]
  · intro P
    obtain ⟨A,hA⟩ := h.represents P
    obtain ⟨B,hB⟩ := h'.represents P
    exact ⟨A-B,by rw [map_sub,hA,hB]; rfl⟩
  intro P Y hY σ
  obtain ⟨B,hB⟩ := h'.represents P
  have hh : δ V M (Y+B) = f P := by
    rw [map_add,hY,hB,AddMonoidHom.sub_apply,sub_add_cancel]
  have hu := h.natural P _ hh σ
  rw [map_add,map_add,h'.natural P _ hB] at hu
  exact eq_sub_of_add_eq hu

theorem ModMap.ext (hd : Algebra.trdeg F M = 1) (h : ModMap f)
    (hp : Moves F P) (he : f P = 0) : f = 0 := by
  ext1 R
  by_cases hr : Moves F R
  · obtain ⟨σ,rfl⟩ := point_conjugacy hd hp hr
    exact (h.natural P 0 (by rw [map_zero,he]) σ).symm.trans
      (by rw [map_zero,map_zero];rfl)
  exact h.constant R hr

omit [IsAlgClosed M] in
theorem ModMap.trace (hd : Algebra.trdeg F M = 1) (h : ModMap f) (hp : Moves F P) :
    ∃ (n : ℕ) (Z : Points V M), n ≠ 0 ∧
      (∀ σ : M →ₐ[F] M, δ V M (Point.map σ Z) = n • f (Point.map σ P)) ∧
      δ V M Z = n • f P ∧ ∀ σ : M →ₐ[F] M, Point.map σ P = P → Point.map σ Z = Z := by
  obtain ⟨A,hA⟩ := h.represents P
  obtain ⟨n,Z,hn,hZ,hfix⟩ := point_trace hd hp A (fun σ hσ => by rw [h.natural P _ hA,hσ,hA])
  refine ⟨n,Z,hn,?_,hZ.trans (by rw [hA]),hfix⟩
  intro σ
  have he : δ V M Z = δ V M (n • A) := by rw [map_nsmul,hZ]
  have ha := congrFun he σ
  change Point.map σ Z - Z = Point.map σ (n • A) - n • A at ha
  have hh := congrArg (δ V M) ha
  rw [map_sub,map_sub,he,sub_left_inj,map_nsmul,map_nsmul,h.natural P _ hA] at hh
  exact hh

end Septic.Deformation

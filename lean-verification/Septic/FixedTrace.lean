import Septic.VariationMaps

/-! Записка 49, §7. Поведение следа над общей точкой
при сдвиге точки на кручение. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    {W V : WeierstrassCurve F} {P : Points W M} {Y : Points V M}

omit [IsAlgClosed M] in
theorem moves_map (hf : algebraicClosure F M = ⊥) (hp : Moves F P)
    (σ : M →ₐ[F] M) : Moves F (Point.map σ P) := by
  by_contra hn
  have he := Point.map_injective σ (fixes hf hn σ)
  exact hn (he.symm ▸ hp)

def OverPoint (P : Points W M) (Y : Points V M) : Prop :=
  ∀ σ : M →ₐ[F] M, Point.map σ P = P → Point.map σ Y = Y

theorem OverPoint.compare (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : Moves F P) (h : OverPoint P Y) {σ τ : M →ₐ[F] M}
    (he : Point.map σ P = Point.map τ P) : Point.map σ Y = Point.map τ Y := by
  obtain ⟨ν,hν⟩ := point_conjugacy hd (moves_map hf hp σ) hp
  apply Point.map_injective ν
  rw [Point.map_map,Point.map_map,h _ (by rw [← Point.map_map,hν]),
    h _ (by rw [← Point.map_map,← he,hν])]

omit [IsAlgClosed M] in
theorem OverPoint.shift (hf : algebraicClosure F M = ⊥)
    (h : OverPoint P Y) (σ : M →ₐ[F] M) {C : Points W M}
    (hc : ¬ Moves F C) (ht : TwoPrimary C)
    (hs : Point.map σ P = P+C) (he : δ V M (Point.map σ Y) = δ V M Y) :
    TwoPrimary (Point.map σ Y-Y) := by
  let D := Point.map σ Y-Y
  have hd : Point.map σ D = D := by
    have hu := congrFun he σ
    exact (map_sub (Point.map σ) _ _).trans hu
  have hh (n : ℕ) : ∃ μ : M →ₐ[F] M, Point.map μ P = P+n • C ∧ Point.map μ Y = Y+n • D := by
    induction n with
    | zero =>
      refine ⟨AlgHom.id F M,?_,?_⟩ <;> rw [zero_smul,add_zero]
      · cases P <;> rfl
      · cases Y <;> rfl
    | succ n ih =>
      obtain ⟨μ,hp,hy⟩ := ih
      refine ⟨σ.comp μ,?_,?_⟩
      · rw [← Point.map_map,hp,map_add,map_nsmul,fixes hf hc,hs,add_smul,one_smul]
        abel
      · rw [← Point.map_map,hy,map_add,map_nsmul,hd,add_smul,one_smul]
        unfold D
        abel
  obtain ⟨n,hn⟩ := ht
  obtain ⟨μ,hp,hy⟩ := hh (2^n)
  rw [hn,add_zero] at hp
  exact ⟨n,add_eq_left.mp (hy.symm.trans (h μ hp))⟩

end Septic.Deformation

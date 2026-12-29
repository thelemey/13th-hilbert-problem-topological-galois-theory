import Septic.ShortMultiples
import Septic.PencilDescent

/-! Записка 49, §7. На общих точках рассматриваем гомоморфизмы,
коммутирующие с вложениями над полем констант. Из совместимости
с отрицанием получаем обычную форму нечётной рациональной карты. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    {W V : WeierstrassCurve F}

abbrev Points (W : WeierstrassCurve F) (M : Type) [Field M] [Algebra F M] :=
  (W.baseChange M).toAffine.Point

def Natural (f : Points W M →+ Points V M) : Prop :=
  ∀ (σ : M →ₐ[F] M) P, f (Point.map σ P) = Point.map σ (f P)

theorem Natural.kill (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    {f : Points W M →+ Points V M} (h : Natural f)
    {P : Points W M} (hp : Moves F P) (h2 : Moves F (P+P))
    (hq : ¬ Moves F (f P)) : f = 0 := by
  have he (Q : Points W M) (hm : Moves F Q) : f Q = f P := by
    obtain ⟨σ,rfl⟩ := point_conjugacy hd hp hm
    rw [h σ,fixes hf hq]
  have hz : f P = 0 := by
    have hh := he _ h2
    rwa [map_add,add_eq_left] at hh
  apply AddMonoidHom.ext
  intro Q
  by_cases hm : Moves F Q
  · exact (he _ hm).trans hz
  have hh := he _ (moves_add hd hf hp hm)
  rw [map_add,add_eq_left] at hh
  exact hh

variable [CharZero M]

theorem fixed_quotient {x y r s : M} (hd : Algebra.trdeg F M = 1)
    (hx : Transcendental F x)
    (h : ∀ σ : M →ₐ[F] M, σ x = x →
      (σ y = y ∧ σ r = r ∧ σ s = s) ∨ (σ y = -y ∧ σ r = r ∧ σ s = -s)) :
    r ∈ F⟮x⟯ ∧ s/y ∈ F⟮x⟯ := by
  let K := F⟮x⟯
  have hb : IsTranscendenceBasis F ![x] :=
    (algebraicIndependent_iff_transcendental.mpr hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by simp [hd])
  letI : Algebra.IsAlgebraic K M := by
    have hh := hb.isAlgebraic_field
    rw [show Set.range ![x] = {x} by ext z; simp [eq_comm]] at hh
    exact hh
  letI : IsAlgClosure K M := ⟨inferInstance,inferInstance⟩
  letI : IsGalois K M := ⟨⟩
  have hh (σ : M ≃ₐ[K] M) : σ r = r ∧ σ (s/y) = s/y := by
    have hs : σ x = x := σ.commutes ⟨_,mem_adjoin_simple_self _ _⟩
    have hm : (σ y = y ∧ σ r = r ∧ σ s = s) ∨ (σ y = -y ∧ σ r = r ∧ σ s = -s) :=
      h (σ.restrictScalars F).toAlgHom hs
    rcases hm with ⟨a,b,c⟩|⟨a,b,c⟩ <;> simp [a,b,c]
  exact ⟨Diagram.mem_of_invariant fun σ => (hh σ).1, Diagram.mem_of_invariant fun σ => (hh σ).2⟩

end Septic.Deformation

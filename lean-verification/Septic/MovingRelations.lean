import Septic.MovingMultiples
import Septic.SevenRelations

/-! Записка 49, §§5–7. Проверка целочисленных соотношений по
модулю постоянных точек над полем слоя. Группа A₇ должна переносить
постоянные точки в постоянные, фиксировать их поточечно не требуется. -/
namespace Septic.Cubic
open WeierstrassCurve Affine Quarter IntermediateField SevenRelations
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    {W : WeierstrassCurve F} {V : WeierstrassCurve M}

def Permuted (F : Type) [Field F] [Algebra F M] (P : Label → V.toAffine.Point) : Prop :=
  ∀ g : A7, ∃ φ : V.toAffine.Point →+ V.toAffine.Point,
    (∀ i, φ (P i) = P (g • i)) ∧ ∀ T, ¬ Moves F T → ¬ Moves F (φ T)

def Independent (F : Type) [Field F] [Algebra F M] (P : Label → V.toAffine.Point) : Prop :=
  ∀ c : Label → ℤ, ¬ Moves F (∑ i, c i • P i) → ∀ i, c i = 0

noncomputable def variations (F : Type) [Field F] [Algebra F M] (W : WeierstrassCurve F) :
    (W.baseChange M).toAffine.Point →+ ((M →ₐ[F] M) → (W.baseChange M).toAffine.Point) where
  toFun P σ := Point.map σ P - P
  map_zero' := by funext σ; simp
  map_add' P Q := by
    funext σ
    simp only [map_add,Pi.add_apply]
    abel

theorem variations_zero (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (P : (W.baseChange M).toAffine.Point) :
    variations F W P = 0 ↔ ¬ Moves F P := by
  constructor
  · intro h
    exact not_moves_of_fixed hd (fun σ => sub_eq_zero.mp (congrFun h σ))
  · intro h
    exact funext fun σ => sub_eq_zero.mpr (fixes hf h σ)

theorem independence (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hw : W.baseChange M = V) {P : Label → V.toAffine.Point}
    (hm : ∀ T : V.toAffine.Point, Moves F T → ∀ n : ℤ, n ≠ 0 → Moves F (n • T))
    (hp : Permuted F P) (hs : Moves F (∑ i, P i))
    (hdiff : ∃ i, Moves F (P i-P 0)) : Independent F P := by
  subst V
  let v := variations (M := M) F W
  have he (T) : v T = 0 ↔ ¬ Moves F T := variations_zero hd hf T
  have hr : Respects ℤ (fun i => v (P i)) := by
    intro c hc g
    obtain ⟨φ,hφ,hcst⟩ := hp g
    simp only [← map_zsmul,← map_sum] at hc
    simp only [← hφ,← map_zsmul,← map_sum]
    exact (he _).mpr (hcst _ ((he _).mp hc))
  obtain ⟨i,hi⟩ := hdiff
  have hn : i ≠ 0 := by
    rintro rfl
    rw [sub_self] at hi
    exact not_moves_zero _ _ hi
  have hlin : LinearIndependent ℤ (fun i => v (P i)) := by
    refine independent_of_tests hr ⟨i,0,hn,?_⟩ ?_
    · intro n h
      rw [← map_sub,← map_zsmul] at h
      exact Classical.byContradiction fun h0 => (he _).mp h (hm _ hi n h0)
    · intro n h
      rw [← map_sum,← map_zsmul] at h
      exact Classical.byContradiction fun h0 => (he _).mp h (hm _ hs n h0)
  intro c hc
  apply Fintype.linearIndependent_iff.mp hlin c
  simp only [← map_zsmul,← map_sum]
  exact (he _).mpr hc

end Septic.Cubic

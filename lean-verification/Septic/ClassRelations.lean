import Septic.CentralClass
import Septic.ClassTests
import Septic.StrongRelations

/-! Записка 49, §7. Совместно с подъёмами всех перестановок
движение суммы и разности исключает соотношения с коэффициентами
в кольце эндоморфизмов групп по модулю постоянных. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    [CharZero F] [CharZero M] {p q : F} {P : Points (model p) M} {W : WeierstrassCurve F}

def ClassIndependent (P : Label → Points W M) : Prop :=
  ∀ c : Label → (Points W M →+ VariationSpace W M),
    (∀ i, ModMap (c i)) → ∑ i, c i (P i) = 0 → ∀ i, c i = 0

omit [CharZero F] [CharZero M] [IsAlgClosed M] in
theorem marks_move {V : WeierstrassCurve M} {P : Label → V.toAffine.Point}
    (hi : Independent F P) (i : Label) : Moves F (P i) := by
  by_contra hn
  have hh := hi (fun j => if i = j then 1 else 0) (by simpa using hn) i
  simp at hh

theorem class_relations (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728) {P : Label → Points (model p) M}
    (hl : Lifted F P) (hi : Independent F P)
    (hv : ∃ i, Moves F (P i-P 0)) : ClassIndependent P := by
  intro c hc hh
  have hs : Moves F (∑ i, P i) := by
    by_contra hn
    exact one_ne_zero (hi (fun _ => 1) (by simpa using hn) 0)
  have ha (g : A7) : ∑ i, c i (P (g • i)) = 0 := by
    obtain ⟨σ,e,hσ,he,ht,hp'',hm⟩ := hl g
    choose Y hY using fun i => (hc i).represents (P i)
    have hu : ¬ Moves F (∑ i, Y i) := by
      apply (variations_zero hd hf _).mp
      rw [map_sum]
      simpa only [hY] using hh
    have hz := (variations_zero hd hf _).mpr (hm _ hu)
    have heq (i) : δ (model p) M (e (Y i)) = c i (P (g • i)) := by
      rw [← hp'']
      exact (hc i).centralizes hd hf hp hp' σ hσ e he ht hm
        (marks_move hi i) (by rw [hp'']; exact marks_move hi _) (hY i)
    rw [map_sum,map_sum] at hz
    simpa only [heq] using hz
  obtain ⟨i,hi'⟩ := hv
  have hn : i ≠ 0 := by
    rintro rfl
    rw [sub_self] at hi'
    exact not_moves_zero _ _ hi'
  apply SevenRelations.class_tests P c ha
  · exact ⟨i,0,hn,fun j hz => sub_eq_zero.mp (((hc j).sub (hc 0)).ext hd hi' hz)⟩
  · exact (hc 0).ext hd hs

end Septic.Deformation

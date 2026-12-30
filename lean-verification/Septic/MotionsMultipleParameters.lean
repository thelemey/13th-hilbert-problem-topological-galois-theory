import Septic.MotionsMultipleSecants

/-! Записка 61. §6. Независимость наклонов, свободных членов и оставшейся координаты. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M K I : Type} [Field F] [Field E] [Field M] [Field K] [Finite I]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : I → M} {f : I → E} {g : E}

def cutParameters (t : I → M) (f : I → E) (g : E) :=
  Sum.elim t (intercepts t f g)

noncomputable def parameterField (F : Type) [Field F] [Algebra F M]
    (t : I → M) (f : I → E) (g : E) := adjoin F (Set.range (cutParameters t f g))

theorem multiple_parameters (hi : AlgebraicIndependent F (joinCoordinates f g))
    (ht : AlgebraicIndependent E t) :
    AlgebraicIndependent F (cutParameters t f g) ∧
      Transcendental (parameterField F t f g) (algebraMap E M g) := by
  let y := algebraMap E M g
  let x := intercepts t f g
  let v := Sum.elim t (joinCoordinates x y)
  let D := adjoin F (Set.range v)
  have he : AlgebraicIndependent F v := by
    apply HasseWitt.independent_generators (hi.sumElim_comp ht)
    rintro (i|(_|i))
    · exact subset_adjoin _ _ (Set.mem_range_self (Sum.inl i))
    · exact subset_adjoin _ _ (Set.mem_range_self (Sum.inr none))
    have hx : intercept (t i) (f i) g ∈ D := subset_adjoin _ _
      (Set.mem_range_self (Sum.inr (some i)))
    have hy : y ∈ D := subset_adjoin _ _ (Set.mem_range_self (Sum.inr none))
    have hu : t i ∈ D := subset_adjoin _ _ (Set.mem_range_self (Sum.inl i))
    have h := D.sub_mem hx (D.mul_mem hu hy)
    rw [intercept,show y = algebraMap E M g from rfl,add_sub_cancel_right] at h
    exact h
  let b : I ⊕ I → I ⊕ Option I := Sum.map id some
  have hb : Function.Injective b := by
    rintro (i|i) (j|j) <;> simp [b]
  have hv : v ∘ b = cutParameters t f g := by funext l;cases l <;> rfl
  refine ⟨hv ▸ he.comp b hb,?_⟩
  have hn : Sum.inr none ∉ Set.range b := by
    rintro ⟨(_|i),hh⟩ <;> simp [b] at hh
  have hm := he.transcendental_adjoin hn
  rw [← Set.range_comp,hv] at hm
  exact IntermediateField.transcendental_adjoin_iff.mpr hm

end Septic.Motions

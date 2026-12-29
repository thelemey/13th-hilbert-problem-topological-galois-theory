import Septic.RelativeForms

/-! Записка 49, §7. Прямая сумма эллиптических форм
и произвольного независимого семейства с постоянной кривой. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F} {L : IntermediateField F M} {u : M}

variable [IsAlgClosed M] [CharZero M] [CharZero F] [Fintype ι]

theorem relative_independent (ht : Algebra.trdeg F M = 1)
    (hf : algebraicClosure F M = ⊥) (hL : CurveField F L) (hu : Transcendental F u)
    (hl : u ∈ L) {d : Derivation F M M} (hd : d u = 1)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    (h : ∀ i, NoPointOver (W i) L) {X : Family W M} (hg : Generates X)
    (a : ι → F) (ha : ∑ i, a i • rate d (X i) ∈ L) : ∀ i, a i = 0 := by
  have hn : d ≠ 0 := by intro hz; rw [hz,Derivation.zero_apply] at hd; exact zero_ne_one hd
  have he (i) : Fixed d ((W i).baseChange M) := by
    obtain ⟨p,_,_,hp⟩ := hw i
    rw [hp]
    exact fixed_model _ _
  have hv (i) : ∃ T : Points (W i) M, rate d T ≠ 0 := by
    obtain ⟨p,hp,hp',he⟩ := hw i
    rw [he]
    exact model_nonzero ht hn hp hp'
  exact Fintype.linearIndependent_iff.mp (rate_independent ht hn he hv hg) a
    (vanishing ht hf hL hu hl hd he h X a ha)

theorem direct_independent (ht : Algebra.trdeg F M = 1)
    (hf : algebraicClosure F M = ⊥) (hL : CurveField F L) (hu : Transcendental F u)
    (hl : u ∈ L) {d : Derivation F M M} (hd : d u = 1)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    (h : ∀ i, NoPointOver (W i) L) {X : Family W M} (hg : Generates X)
    {α : Type} [Fintype α] {b : α → M} (hb : ∀ j, b j ∈ L) (hi : LinearIndependent F b) :
    LinearIndependent F (Sum.elim (fun i => rate d (X i)) b) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl,Sum.elim_inr] at hc
  have ha : ∑ i, c (.inl i) • rate d (X i) ∈ L := by
    rw [eq_neg_of_add_eq_zero_left hc]
    exact L.neg_mem (L.sum_mem fun j _ => by
      rw [Algebra.smul_def]; exact L.mul_mem (L.algebraMap_mem _) (hb j))
  have hz := relative_independent ht hf hL hu hl hd hw h hg (fun i => c (.inl i)) ha
  have hb' : ∀ j, c (.inr j) = 0 := Fintype.linearIndependent_iff.mp hi (fun j => c (.inr j))
    (by simpa only [hz,zero_smul,Finset.sum_const_zero,zero_add] using hc)
  exact Sum.rec hz hb'

end Septic.ConstantCurve

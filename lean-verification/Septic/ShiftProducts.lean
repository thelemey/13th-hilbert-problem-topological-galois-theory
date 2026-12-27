import Septic.SimpleOdd

/-! Записка 43, лемма 3. Произведения по двум непересекающимся
наборам простых нулей дают разные квадратные классы. -/
namespace Septic
open Polynomial IntermediateField Finset
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] {p : M}

noncomputable def shiftFactor (p : M) (a : F) : F⟮p⟯ :=
  algebraMap F F⟮p⟯ a - (⟨p,mem_adjoin_simple_self F p⟩ : F⟮p⟯)

noncomputable def shiftProduct (p : M) (t : Label → F) (s : Finset Label) :=
  ∏ i ∈ s, shiftFactor p (t i)

theorem shiftProduct_ne (hp : Transcendental F p) (t : Label → F) (s : Finset Label) :
    shiftProduct p t s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _ h
  have he : algebraMap F M (t i) - p = 0 := congrArg F⟮p⟯.val h
  rw [← sub_eq_zero.mp he] at hp
  exact hp (isAlgebraic_algebraMap _)

theorem shiftProduct_eval (p : M) (t : Label → F) (s : Finset Label) :
    aeval p (∏ i ∈ s, (C (t i) - X)) = F⟮p⟯.val (shiftProduct p t s) := by
  simp only [map_prod,map_sub,aeval_C,aeval_X,shiftProduct]
  rfl

theorem shiftProduct_separate (hp : Transcendental F p) {t u : Label → F}
    (hi : Function.Injective t) (hd : ∀ i j, t i ≠ u j) {s : Finset Label} (hs : s.Nonempty) :
    ¬IsSquare (shiftProduct p t s * shiftProduct p u s) := by
  obtain ⟨i,hi'⟩ := hs
  rintro ⟨r,hr⟩
  let P := ∏ j ∈ s, (C (t j) - X)
  let Q := ∏ j ∈ s, (C (u j) - X)
  have hh : rootMultiplicity (t i) (P*Q) = 1 := by
    unfold P
    rw [← mul_prod_erase s (fun j => C (t j)-X) hi',mul_assoc]
    apply simple_linear
    simp only [Q,eval_mul,eval_prod,eval_sub,eval_C,eval_X]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (hi.ne (mem_erase.mp hj).1))
      (prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hd i j).symm)
  apply simple_odd hp hh r.property
  rw [map_mul,show aeval p P = _ from shiftProduct_eval p t s,
    show aeval p Q = _ from shiftProduct_eval p u s,← map_mul,hr,map_mul]
  rfl

end Septic

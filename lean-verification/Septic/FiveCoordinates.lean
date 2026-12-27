import Septic.FiveRank

/-! Записка 46. Даже после замены одной метки и последующей
проективной нормировки среди оставшихся шести координат
нельзя получить все значения из одного параметра. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b c d i j : Label} {A : Finset Label}

theorem ProjectivePair.frame_eq (h : ProjectivePair t x) (a b c : Label) :
    fourFrame x a b c = fourFrame t a b c := by
  obtain ⟨A,B,C,D,hd,he⟩ := h
  have hh : fractional A B C D ∘ t = x := by
    funext l
    exact (div_eq_iff (he.finite hd l)).mpr ((he l).symm.trans (mul_comm _ _))
  rw [← hh]
  funext l
  simp only [fourFrame,cross_fractional hd (he.finite hd)]

theorem pair_in_field {u w : M} (h : AlgebraicIndependent k ![u,w])
    {D : IntermediateField k M} (hu : u ∈ D) (hw : w ∈ D) : 2 ≤ Algebra.trdeg k D := by
  let z : Fin 2 → D := ![⟨u,hu⟩,⟨w,hw⟩]
  have he : D.val ∘ z = ![u,w] := by funext l;fin_cases l <;> rfl
  have hi : AlgebraicIndependent k z := AlgebraicIndependent.of_comp D.val (he.symm ▸ h)
  simpa using hi.cardinalMk_le_trdeg

variable [CharZero k] [CharZero M] [IsAlgClosed k]
theorem five_coordinates (r : Realizes k t) (ht : Function.Injective t)
    (hr : crossRank k t = 2) {y : Label → M} (h : ProjectivePair y x)
    (ha : A.card = 4) (hi : i ∉ A) (hy : ∀ l ∈ insert i A, y l = t l)
    {D : IntermediateField k M} (hx : ∀ l, x l ∈ D) : 2 ≤ Algebra.trdeg k D := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := card_eq_four.mp ha
  have hh := five_rank r ht hr hab hac had hbc hbd hcd (show i ∉ _ by rwa [← he])
  have hz (l) (hl : l ∈ insert i A) : fourFrame t a b c l ∈ D := by
    have hu : fourFrame y a b c l = fourFrame t a b c l := by
      have hh (n) (hn : n ∈ ({a,b,c,d} : Finset Label)) := hy n (mem_insert_of_mem (he.symm ▸ hn))
      simp only [fourFrame,cross,hy l hl,hh a (by simp),hh b (by simp),hh c (by simp)]
    rw [← hu,← h.frame_eq]
    unfold fourFrame cross
    split
    · exact D.zero_mem
    exact D.inv_mem (D.sub_mem (D.div_mem
        (D.mul_mem (D.sub_mem (hx l) (hx a)) (D.sub_mem (hx b) (hx c)))
        (D.mul_mem (D.sub_mem (hx l) (hx c)) (D.sub_mem (hx b) (hx a)))) (by simp))
  exact pair_in_field hh (hz i (mem_insert_self _ _)) (hz d (by simp [he]))

omit [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem one_parameter_impossible
    (hr : ∀ D : IntermediateField k M, (∀ l, x l ∈ D) → 2 ≤ Algebra.trdeg k D)
    {p : M} (hx : ∀ l, IsAlgebraic k⟮p⟯ (x l)) : False := by
  let F := k⟮p⟯
  let D := algebraicClosure F M
  have hu := hr (D.restrictScalars k)
    (fun l => mem_algebraicClosure_iff.mpr (hx l))
  change 2 ≤ Algebra.trdeg k D at hu
  letI : FaithfulSMul F D := (faithfulSMul_iff_algebraMap_injective F D).mpr (algebraMap F D).injective
  rw [← trdeg_add_eq k F,trdeg_eq_zero (R := F),add_zero] at hu
  have hh := hu.trans (rank_simple p)
  norm_num at hh

end Septic

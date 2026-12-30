import Septic.CostHead

/-! Записка 60. §3. Делимость индекса на произведение хвостовых инвариантных множителей. -/
namespace Septic.Cost
open Finset Subgroup
open scoped Classical
variable {A : Type} [CommGroup A] [Finite A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {q d n : ℕ} {m l : ι → ℕ} {S : Finset ι}

theorem cut_factor [∀ i, NeZero (m i)] (e : A ≃* Cycles m) (hq : 0 < q)
    (hh : ∀ i ∈ S, q ∣ m i) (ht : ∀ i ∉ S, m i ∣ q)
    (hs : q^S.card = q^d) (B : Subgroup A) (hr : Group.rank B ≤ d) :
    (∏ i ∈ Sᶜ, m i) ∣ B.index := by
  let l i := if i ∈ S then q else m i
  haveI : ∀ i, NeZero (l i) := by
    intro i
    unfold l
    split
    · exact ⟨hq.ne'⟩
    infer_instance
  have hd (i) : l i ∣ m i := by
    unfold l
    split
    · exact hh _ ‹_›
    exact dvd_refl _
  have hl (i) : l i ∣ q := by
    unfold l
    split
    · exact dvd_refl _
    exact ht _ ‹_›
  apply cycles_factor e hd hl hq _ B hr
  rw [← prod_mul_prod_compl S]
  have h₁ : ∏ i ∈ S, l i = q^d := by
    rw [← hs,← prod_const]
    exact prod_congr rfl fun i hi => if_pos hi
  rw [h₁]
  exact congrArg (q^d * ·) (prod_congr rfl fun i hi => if_neg (mem_compl.mp hi))

def first (n d : ℕ) := univ.filter fun i : Fin n => i.val < d

theorem first_size (n d : ℕ) : (first n d).card = min n d := by
  by_cases hd : d < n
  · have he : first n d = Iio (⟨d,hd⟩ : Fin n) := by
      ext i
      simp only [first,mem_filter,mem_univ,true_and,mem_Iio]
      rfl
    rw [he,Fin.card_Iio,min_eq_right hd.le]
  have he : first n d = univ := filter_true_of_mem fun i _ => by omega
  rw [he,card_univ,Fintype.card_fin,min_eq_left (by omega)]

variable {w : Fin n → ℕ} [∀ i, NeZero (w i)]

def tailOrder (w : Fin n → ℕ) (d : ℕ) := ∏ i ∈ (first n d)ᶜ, w i

theorem invariant_factor (e : A ≃* Cycles w)
    (hw : ∀ i j, i ≤ j → w j ∣ w i)
    (B : Subgroup A) (hr : Group.rank B ≤ d) : tailOrder w d ∣ B.index := by
  by_cases hd : d < n
  · let i : Fin n := ⟨d,hd⟩
    apply cut_factor (S:=first n d) e (NeZero.pos (w i)) _ _ _ B hr
    · intro j hj
      exact hw j i (mem_filter.mp hj).2.le
    · intro j hj
      exact hw i j (le_of_not_gt (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)))
    rw [first_size,min_eq_right hd.le]
  have he : first n d = univ := filter_true_of_mem fun i _ => by omega
  simp [tailOrder,he]

theorem invariant_gcd (e : A ≃* Cycles w)
    (hw : ∀ i j, i ≤ j → w j ∣ w i) (d : ℕ) : indexGcd A d = tailOrder w d := by
  apply Nat.dvd_antisymm
  · rw [tailOrder,← drop_index e]
    apply gcd_factor
    exact (drop_rank e _).trans ((first_size n d).trans_le (min_le_right _ _))
  exact factor_gcd (invariant_factor e hw)

end Septic.Cost

import Septic.SignGenus

/-! Записка 46, §7. Совпадения с данным разбиением считаются с
кратностями. Перенос должен быть инъективен на множестве мест. -/
namespace Septic
open Finset
variable {ι : Type} {Z : Finset ι} {d : ι → SignProfile} {m ε W : ι → ℤ}
    {h : ℤ} {g : ℕ} {a : ℕ → ℤ}

def WeightedOrbits (Z : Finset ι) (d : ι → SignProfile) (m : ι → ℤ) : Prop :=
  ∀ σ : A7, ∃ f : ι → ι, Set.InjOn f (↑Z) ∧
    ∀ P ∈ Z, f P ∈ Z ∧ m (f P) = m P ∧ shiftLabels σ (d P).A = (d (f P)).A

def UniformSigns (Z : Finset ι) (d : ι → SignProfile) (m : ι → ℤ) (a : ℕ → ℤ) : Prop :=
  ∀ A : Finset Label, A.card ≤ 3 → ∑ P ∈ Z with (d P).A = A, m P = a A.card

open MulAction in
theorem move_small_labels {A B : Finset Label} (ha : A.card ≤ 3) (hb : B.card = A.card) :
    ∃ σ : A7, shiftLabels σ A = B := by
  letI : IsMultiplyPretransitive A7 Label (Nat.card Label - 2) :=
    AlternatingGroup.isMultiplyPretransitive Label
  letI : IsMultiplyPretransitive A7 Label A.card :=
    isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label];omega) (Nat.sub_le _ _)
  obtain ⟨σ,hσ⟩ := MulAction.exists_smul_eq A7 (A.orderEmbOfFin rfl).toEmbedding
    (B.orderEmbOfFin hb).toEmbedding
  exact ⟨σ,shift_labels_eq σ rfl hb (fun i => DFunLike.congr_fun hσ i)⟩

theorem WeightedOrbits.le (o : WeightedOrbits Z d m) (hm : ∀ i ∈ Z, 0 ≤ m i)
    {A B : Finset Label} (ha : A.card ≤ 3) (hb : B.card = A.card) :
    ∑ i ∈ Z with (d i).A = A, m i ≤ ∑ i ∈ Z with (d i).A = B, m i := by
  classical
  obtain ⟨σ,hσ⟩ := move_small_labels ha hb
  obtain ⟨f,hf,hs⟩ := o σ
  let U := Z.filter fun i => (d i).A = A
  have he : U.image f ⊆ Z.filter fun i => (d i).A = B := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hi',ha'⟩ := mem_filter.mp hi
    obtain ⟨hp,_,hq⟩ := hs i hi'
    exact mem_filter.mpr ⟨hp,by rw [← hq,ha',hσ]⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := m) he
    (fun i hi _ => hm i (mem_filter.mp hi).1))
  rw [sum_image (hf.mono (show (↑U : Set ι) ⊆ ↑Z from fun _ hi => (mem_filter.mp hi).1))]
  exact le_of_eq (sum_congr rfl fun i hi => (hs i (mem_filter.mp hi).1).2.1.symm)

theorem WeightedOrbits.uniform (o : WeightedOrbits Z d m) (hm : ∀ i ∈ Z, 0 ≤ m i) :
    ∃ a : ℕ → ℤ, UniformSigns Z d m a := by
  have h (n : ℕ) (hn : n ≤ 3) : ∃ A : Finset Label, A.card = n := by
    obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr
      (show n ≤ (univ : Finset Label).card from hn.trans (by decide))
    exact ⟨A,(mem_powersetCard.mp hA).2⟩
  choose! A hA using h
  refine ⟨fun n => ∑ i ∈ Z with (d i).A = A n, m i,fun B hb => ?_⟩
  have he := hA _ hb
  exact le_antisymm (o.le hm hb he) (o.le hm (he.trans_le hb) he.symm)

end Septic

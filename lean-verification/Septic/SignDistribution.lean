import Septic.UniformSigns

/-! Записка 46. Суммирование локальных вкладов
по 1, 7, 21 и 35 разбиениям. -/
namespace Septic
open Finset
variable {ι : Type} {Z : Finset ι} {d : ι → SignProfile} {m ε W : ι → ℤ}
    {h : ℤ} {g : ℕ} {a : ℕ → ℤ}

theorem UniformSigns.by_size (u : UniformSigns Z d m a) {n : ℕ} (hn : n ≤ 3) :
    ∑ i ∈ Z with (d i).A.card = n, m i = Nat.choose 7 n * a n := by
  let B := Z.filter fun i => (d i).A.card = n
  let T := (univ : Finset Label).powersetCard n
  have ht (i) (hi : i ∈ B) : (d i).A ∈ T :=
    mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hi).2⟩
  have hs (A) (ha : A ∈ T) : ∑ i ∈ B with (d i).A = A, m i = a n := by
    have hc := (mem_powersetCard.mp ha).2
    have he : B.filter (fun i => (d i).A = A) = Z.filter (fun i => (d i).A = A) := by
      ext i
      simp only [B,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2,hc]⟩,h.2⟩⟩
    rw [he,u A (hc.trans_le hn),hc]
  rw [← sum_fiberwise_of_maps_to ht m,sum_congr rfl hs,sum_const,nsmul_eq_mul]
  simp [T,card_powersetCard,Label]

theorem UniformSigns.weighted (u : UniformSigns Z d m a) (f : ℕ → ℤ) :
    ∑ i ∈ Z, m i * f (d i).A.card =
      a 0*f 0 + 7*a 1*f 1 + 21*a 2*f 2 + 35*a 3*f 3 := by
  have ht (i) (_ : i ∈ Z) : (d i).A.card ∈ range 4 := mem_range.mpr (Nat.lt_succ_of_le (d i).small)
  have he (n) (hn : n ∈ range 4) :
      ∑ i ∈ Z with (d i).A.card = n, m i * f (d i).A.card =
        (Nat.choose 7 n : ℤ) * a n * f n := by
    rw [← u.by_size (Nat.le_of_lt_succ (mem_range.mp hn)),sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [← sum_fiberwise_of_maps_to ht,sum_congr rfl he]
  have h₀ : Nat.choose 7 0 = 1 := by decide
  have h₁ : Nat.choose 7 1 = 7 := by decide
  have h₂ : Nat.choose 7 2 = 21 := by decide
  have h₃ : Nat.choose 7 3 = 35 := by decide
  simp only [sum_range_succ,sum_range_zero,zero_add,h₀,h₁,h₂,h₃,Nat.cast_one,one_mul,
    Nat.cast_ofNat]

theorem UniformSigns.nonneg (u : UniformSigns Z d m a) (hm : ∀ i ∈ Z, 0 ≤ m i)
    {n : ℕ} (hn : n ≤ 3) : 0 ≤ a n := by
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr
    (show n ≤ (univ : Finset Label).card from hn.trans (by decide))
  have he := (mem_powersetCard.mp hA).2
  have hh := u A (he.trans_le hn)
  rw [he] at hh
  rw [← hh]
  exact sum_nonneg fun i hi => hm i (mem_filter.mp hi).1

end Septic

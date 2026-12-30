import Septic.CurveIndexOrbitWeight

/-! Записка 04. §4. Вклад одного и двух левых смежных классов в сумму нулей. -/
namespace Septic.CurveIndex
open Finset MulAction
open scoped Classical
variable {G X : Type} [Group G] [Fintype G] [MulAction G X] {H : Subgroup G}

noncomputable def cosetList (H : Subgroup G) (g : G) : Finset G :=
  (univ : Finset H).map ⟨fun h => g * h.val,
    fun _ _ he => Subtype.ext (mul_left_cancel he)⟩

theorem coset_weight {n : G → ℕ} (hn : ∀ g, ∀ h ∈ H, n (g*h) = n g) (g : G) :
    ∑ t ∈ cosetList H g, n t = Nat.card H * n g := by
  rw [cosetList,sum_map]
  have hh (t : H) : n (g*t.val) = n g := hn _ _ t.property
  simp [hh,Nat.card_eq_fintype_card]

theorem coset_le {n : G → ℕ} (hn : ∀ g, ∀ h ∈ H, n (g*h) = n g) (g : G) :
    Nat.card H * n g ≤ ∑ t, n t := by
  rw [← coset_weight hn g]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem two_cosets_le {n : G → ℕ} (hn : ∀ g, ∀ h ∈ H, n (g*h) = n g)
    {g : G} (hg : g ∉ H) : Nat.card H * (n 1 + n g) ≤ ∑ t, n t := by
  have hd : Disjoint (cosetList H 1) (cosetList H g) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨a,_,ha⟩ := mem_map.mp h₁
    obtain ⟨b,_,hb⟩ := mem_map.mp h₂
    change 1 * a.val = x at ha
    change g * b.val = x at hb
    rw [one_mul] at ha
    exact hg ((H.mul_mem_cancel_right b.property).mp (by rw [hb,← ha];exact a.property))
  rw [mul_add,← coset_weight hn 1,← coset_weight hn g,← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

end Septic.CurveIndex

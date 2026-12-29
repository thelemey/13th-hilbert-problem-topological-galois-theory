import Septic.TorusGroup
import Septic.TorusSplitting

/-! Записка 57. §2. Независимость классов исходных переменных по модулю квадратов. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

theorem flip_product {σ : Ω ≃ₐ[k] Ω} {s : Finset (Fin n)} {i : Fin n} (hs : i ∈ s)
    (hσ : ∀ j, σ (y j) = signed (bit i j) (y j)) :
    σ (∏ j ∈ s, y j) = -(∏ j ∈ s, y j) := by
  have he : σ (∏ j ∈ s.erase i, y j) = ∏ j ∈ s.erase i, y j := by
    rw [map_prod]
    exact prod_congr rfl fun j hj => by simp [hσ,bit,signed,(mem_erase.mp hj).1]
  rw [← mul_prod_erase s y hs,map_mul,he,hσ]
  simp [bit,signed]

theorem square_free [CharZero Ω] (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
    (s : Finset (Fin n)) (hs : s.Nonempty) (a : generated k x) :
    a.val ^ 2 ≠ ∏ i ∈ s, x i := by
  intro he
  let F := generated k x
  let L := radicals k x y
  let Y := inside F y
  obtain ⟨i,hi'⟩ := hs
  obtain ⟨σ,hσ⟩ := realize hi hy (bit i)
  let w := ∏ j ∈ s, Y j
  have hn : w ≠ 0 := prod_ne_zero_iff.mpr fun j _ hj =>
    radical_ne hi hy j (congrArg Subtype.val hj)
  have hh : w ^ 2 = (algebraMap F L a)^2 := by
    apply L.val.injective
    rw [map_pow,map_pow]
    change (L.val (∏ j ∈ s, Y j))^2 = a.val^2
    rw [he,map_prod,← prod_pow]
    exact prod_congr rfl fun j _ => hy j
  have hf : σ w = w := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with h|h
    · rw [h,σ.commutes]
    rw [h,map_neg,σ.commutes]
  have hu : -w = w := (flip_product hi' hσ).symm.trans hf
  exact mul_ne_zero (show (2:L) ≠ 0 by norm_num) hn (by linear_combination -hu)

end Septic.Torus

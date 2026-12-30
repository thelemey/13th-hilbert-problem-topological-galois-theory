import Septic.PriceSections
import Mathlib.Algebra.Module.Submodule.Union

/-! Записка 58. §2. Одновременное достижение всех полюсов одной функцией. -/
namespace Septic.Price
open MvPolynomial Finset Module
open scoped Classical
variable {k D ι Γ B : Type} [Field k] [Field D] [Algebra k D]
    [LinearOrderedCommGroupWithZero Γ] {p : MvPolynomial ι D}
variable (v : B → Valuation D Γ) (hv : ∀ i a, v i (algebraMap k D a) ≤ 1) (d : B → Γ)

noncomputable def lower (h₀ : ∀ i, 0 < d i) (i : B) : Submodule k (sections k v hv d) where
  carrier := {z | v i z.val < d i}
  zero_mem' := by
    change v i 0 < _
    rw [map_zero]
    exact h₀ i
  add_mem' := fun hx hy => (v i).map_add_lt hx hy
  smul_mem' a z hz := by
    change v i (a • (z.val : D)) < d i
    rw [Algebra.smul_def,map_mul]
    exact (mul_le_of_le_one_left zero_le' (hv i a)).trans_lt hz

include hv in
theorem reach [Infinite k] (hs : ∀ i, Size p (v i) (d i))
    (hd : ∀ i, 1 ≤ d i) (hf : {i | 1 < d i}.Finite) :
    ∃ z : D, ∀ i, max 1 (v i z) = d i := by
  let S := {i | 1 < d i}
  letI : Finite S := hf.to_subtype
  let h₀ (i : B) : 0 < d i := lt_of_lt_of_le zero_lt_one (hd i)
  let T (i : S) := lower v hv d h₀ i.val
  have hn (i : S) : T i ≠ ⊤ := by
    obtain ⟨t,ht⟩ := (hs i.val).2
    let a : sections k v hv d := ⟨coeff t p,fun j => (hs j).1 t⟩
    intro he
    have hh : a ∈ T i := by rw [he];trivial
    exact (ne_of_lt (show v i.val (coeff t p) < d i.val from hh)) ht
  obtain ⟨a,ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top T hn
  refine ⟨a.val,fun i => le_antisymm (max_le (hd i) (a.property i)) ?_⟩
  rcases (hd i).eq_or_lt with h|h
  · rw [← h]
    exact le_max_left _ _
  exact le_max_of_le_right (le_of_not_gt (ha ⟨i,h⟩))

end Septic.Price

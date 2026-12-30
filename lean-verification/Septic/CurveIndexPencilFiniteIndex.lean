import Septic.CurveIndexPencilDouble
import Septic.CurveIndexPencilFiniteCycle

/-! Записка 04. §4. Полный список индексов инерции над конечными значениями параметра. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}

variable [CharZero M]

theorem root_index (hj : j = 1 ∨ j = 2) (hx : OnPencil j s x) :
    (pencil j s).rootMultiplicity x =
      if s = 0 then 7 else if s = criticalParameter j M ∧ x = criticalMark j M then 2 else 1 := by
  by_cases hs : s = 0
  · subst s
    have he : x = 0 := pow_eq_zero (n:=7) (by simpa [OnPencil] using hx)
    rw [he,if_pos rfl,show pencil j (0:M) = (X-C 0)^7 by simp [pencil]]
    rw [rootMultiplicity_X_sub_C_pow]
  rw [if_neg hs]
  split
  · next h =>
      rw [h.1,h.2]
      exact pencil_double hj M
  next h =>
    have hp := (rootMultiplicity_pos (pencil_monic (j:=j) (by omega) s).ne_zero).mpr
      (pencil_root.mpr hx)
    apply le_antisymm _ hp
    exact le_of_not_gt fun hu => h (pencil_only_double hj hs hu).symm

variable [IsAlgClosed k] [CharZero k] [IsGalois k⟮s⟯ M]

theorem pencil_finite_index (hj : j = 1 ∨ j = 2)
    (h : CurveField k M) (ht : Transcendental k s)
    (hz : sevenPolynomial z = pencil j s) (hi : Function.Injective z)
    (hg : adjoin k⟮s⟯ (Set.range z) = ⊤) (hs : Value w s a) :
    Nat.card (inertia k⟮s⟯ w) =
      if a = 0 then 7 else if a = criticalParameter j k then 2 else 1 := by
  obtain ⟨u,hu,he⟩ := pencil_reduction h (j:=j) (by omega) hz hs
  have hc := pencil_cycle (j:=j) (by omega) (by omega) h ht hz hi hs hu he
  apply label_index h ht hg hc
  · intro i
    rw [root_index hj (pencil_at he i)]
    by_cases h₀ : a = 0
    · simp [h₀]
    by_cases h₁ : a = criticalParameter j k
    · simp only [if_neg h₀,if_pos h₁]
      split <;> decide
    simp [h₀,h₁]
  by_cases h₀ : a = 0
  · have hd := (hc 0).divides
    rw [root_index hj (pencil_at he 0),if_pos h₀] at hd
    rw [if_pos h₀]
    exact hd
  rw [if_neg h₀]
  by_cases h₁ : a = criticalParameter j k
  · subst a
    obtain ⟨i,hi'⟩ := (pencil_labels he _).mpr (critical_data hj k).2.1
    have hd := (hc i).divides
    rw [hi',pencil_double hj] at hd
    rw [if_pos rfl]
    exact hd
  rw [if_neg h₁]
  exact one_dvd _

end Septic.CurveIndex

import Septic.WildStart

/-! Записка 56. §1. Заключение теоремы 1 для любого набора целых сдвигов в выбранном месте. -/
namespace Septic.Wild
open Finset Module IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
    {D : IntermediateField K Ω} {W : ValuationSubring Ω}
    {x : Label → Ω} {l : K} {a b c : Ω}

def TowerResult (D : IntermediateField K Ω) (W : ValuationSubring Ω)
    (a b c : Ω) (x : Label → Ω) (l : K) : Prop :=
  let B := orientedBase K a b c x
  let L := (septicField K a b c x).restrictScalars K
  let E := B ⊔ D
  ∀ (n : ℕ) (y d : ℕ → Ω), y 0 = a → (∀ i < n, d i ∈ D ∧ d i ∈ W) →
    (∀ i < n, y (i+1)^17-y (i+1) = y i + d i) →
    (∀ i ≤ n, let F := stage E y i
              (F ⊓ L = B ∧ ∀ (j : Label) (w : Ω), w ∈ F⟮x j⟯ →
                Ninety.f (algebraMap K Ω l) w ∈ F → w ∈ F) ∧
              extensionDegree E F = 17^i) ∧
    ∀ i < n, extensionDegree (stage E y i) (stage E y (i+1)) = 17

theorem Starts.result (h : Starts D W a b c x l) (hx : RootLabels a b c x) :
    TowerResult D W a b c x l := by
  let E := orientedBase K a b c x ⊔ D
  intro n y d hy hd he
  have ha : a ∈ coeffField K a b c := subset_adjoin K _ (Set.mem_range_self (0 : Fin 3))
  have hu : y 0 ∈ E := by
    rw [hy]
    exact (show orientedBase K a b c x ≤ E from le_sup_left) (coeff_le_oriented K a b c x ha)
  have hh : Ready E x (algebraMap K Ω l) {d | d ∈ D ∧ d ∈ W} (y 0) := by rw [hy];exact h
  have hs : {d | d ∈ D ∧ d ∈ W} ⊆ (E : Set Ω) :=
    fun d hd => (show D ≤ E from le_sup_right) hd.1
  exact all_stages hh hu hs hd he hx le_sup_left (E.algebraMap_mem _)

end Septic.Wild

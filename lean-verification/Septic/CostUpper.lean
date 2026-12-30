import Septic.CostCompression

/-! Записка 60. §§1,4. Верхняя оценка из теоремы 1 и обе границы для общей септики. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p d : ℕ}

open scoped Nat
variable [CharZero k] [CharZero Ω] [IsAlgClosed Ω]

theorem factorial_descent (hi : AlgebraicIndependent k x) (hd : 1 ≤ d) (hu : d ≤ n-2) :
    ∃ e ∈ degrees k x d, e ≤ (n-d-1) ! := by
  let m := n-d-1
  have hn : n = m + (d+1) := by unfold m;omega
  let e : Fin m ⊕ Fin (d+1) ≃ Fin n := finSumFinEquiv.trans (finCongr hn.symm)
  obtain ⟨t,E,h,he,ht,hp,hb⟩ := coefficient_field hi e (by omega)
  exact ⟨_,⟨hp,E,he,rfl,cut_descent hi he h ht hd (by omega) hn⟩,hb⟩

theorem theorem_one_upper (hi : AlgebraicIndependent k x) (hd : 1 ≤ d) (hu : d ≤ n-2) :
    minimum k x d ≤ (n-d-1) ! := by
  obtain ⟨a,ha,hb⟩ := factorial_descent hi hd hu
  exact (Nat.sInf_le ha).trans hb

theorem theorem_one [IsAlgClosed k] (hi : AlgebraicIndependent k x)
    (hd : 1 ≤ d) (hu : d ≤ n-2) :
    (∀ e ∈ degrees k x d, divisor n d ∣ e) ∧ minimum k x d ≤ (n-d-1) ! := by
  refine ⟨?_,theorem_one_upper hi hd hu⟩
  rintro a ⟨_,E,he,hf,h⟩
  rw [← hf]
  exact theorem_one_lower hi he h

theorem septic_bounds [IsAlgClosed k] {x : Label → Ω} (hi : AlgebraicIndependent k x) :
    (12 ∣ minimum k x 1 ∧ minimum k x 1 ≤ 120) ∧
    (2 ∣ minimum k x 2 ∧ minimum k x 2 ≤ 24) := by
  exact ⟨⟨seven_one ▸ minimum_dvd hi 1,theorem_one_upper hi (by decide) (by decide)⟩,
    ⟨seven_two ▸ minimum_dvd hi 2,theorem_one_upper hi (by decide) (by decide)⟩⟩

end Septic.Cost

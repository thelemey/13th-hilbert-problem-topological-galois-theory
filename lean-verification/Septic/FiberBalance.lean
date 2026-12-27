import Septic.FiberSums

/-! Записка 45. Из сумм главных дивизоров и оценки ветвления
выводится баланс с локальными весами в каждой точке диагонали. -/
namespace Septic
open Finset
open scoped WithZero
variable {ι k M : Type} [Field k] [CharZero k] [Field M] [Algebra k M]
    {S : Finset ι} {V : ι → Valuation M ℤᵐ⁰} {D : IntermediateField k M}
    {y t : Label → M} {p q s : M} {g : ℕ}
    [CharZero M]
namespace FiberFamily
variable (h : FiberFamily D S V y t p q s g)
include h

theorem balance (hf : FreeCross k t) :
    ∃ d : ι → SignProfile,
      SignBalance (diagonalSet S V p q) d (fun P => diagonalOrder (V P) p q)
        (fun P => (oddCount (V P) t p : ℤ)) (fun P => tripleWeight (V P) t (fiberVector y t q))
        (vectorHeight S V (fiberVector y t q)) g ∧
      ∀ P ∈ diagonalSet S V p q, ProfileAt (V P) y t p q (d P) := by
  have he (P : ι) (hp : P ∈ diagonalSet S V p q) : ∃ d, ProfileAt (V P) y t p q d := by
    obtain ⟨hp',ho⟩ := mem_filter.mp hp
    exact h.profile (h.constants P hp') h.labels hf ho
  letI : Nonempty SignProfile := ⟨⟨∅,none,by decide,by simp⟩⟩
  choose! d hd using he
  refine ⟨d,⟨?_,?_,?_,h.ramification,fun P hp => (hd P hp).weight⟩,hd⟩
  · have hh := h.height
    have hp := h.positive
    omega
  · rw [diag_sum h.distinct (fun _ _ he => he),diagonal_order_sum h.sums.diff,h.height]
  · have hz (P : ι) (hp : P ∈ S) (ho : diagonalOrder (V P) p q = 0) :
        tripleWeight (V P) t (fiberVector y t q) = 0 :=
      sum_eq_zero fun T _ => h.off_diag (h.constants P hp) h.labels ho T
    rw [diag_sum h.distinct hz,triple_balance h.sums.sections]

end FiberFamily
end Septic

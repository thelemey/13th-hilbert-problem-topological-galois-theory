import Septic.SixObstruction
import Septic.FiveObstruction
import Septic.MarkedReduction

/-! Записка 46. Безусловное исключение отмеченных мест
для гамильтоновой конфигурации с рангом квадратов два. -/
namespace Septic
open Finset IntermediateField
open scoped WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {S : Finset (Valuation M ℤᵐ⁰)}
    {y t : Label → M} {p q s : M} {g : ℕ} {v : Valuation M ℤᵐ⁰}
    {d : Valuation M ℤᵐ⁰ → SignProfile}


variable [CharZero k] [CharZero M] [IsAlgClosed k]

theorem no_remaining_group (r : Realizes k t) (ht : Function.Injective t)
    (hr : crossRank k t = 2) (i : Label) : ¬ RemainingGroup t i := by
  intro hh
  obtain ⟨B,hi,hb,he⟩ := hh.five r ht hr
  obtain ⟨l,hl,hf⟩ := repeated_duplicate (t := t) hb hi
  rw [hf] at he
  exact no_duplicate r ht hr hl.symm he

variable [IsAlgClosed (fiberBase k y)]

theorem BranchFiber.unmarked (h : BranchFiber y t p q s)
    (r : Realizes k y) (hi : Function.Injective y) (hc : CurveField (fiberBase k y) M)
    (hz : crossRank k (fun i => y i^2) = 2)
    (ht : ∀ i, t i ∈ fiberBase k y) (hh : HasHamilton y) :
    Unmarked (fiberBase k y) t p q := by
  intro v hv ho i
  by_contra hn
  have hr : Realizes k (fun j => y j^2) := by
    intro g
    obtain ⟨σ,hσ⟩ := r g
    exact ⟨σ,fun j => by rw [map_pow,hσ]⟩
  exact no_remaining_group hr (square_injective r hi) hz i
    (h.marked_reduction r hi hc ht hh hv ho (Nat.pos_of_ne_zero hn))

end Septic

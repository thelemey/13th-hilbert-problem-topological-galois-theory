import Septic.RatioOrders

/-! Записка 45. Перенос максимума по всем парам и максимума
по строке без выбора матрицы замены координат в поле констант. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}
    {v' : Valuation M ℤᵐ⁰} {g : A7}

structure RatioTransport (v v' : Valuation M ℤᵐ⁰) (y : Label → M) (g : A7) : Prop where
  orders : ∀ i j, ratioOrder v y i j = ratioOrder v' y (g • i) (g • j)
  units : ∀ i j, v (y i / y j - 1) = v' (y (g • i) / y (g • j) - 1)

namespace RatioTransport

theorem of_map {k : Type} [Field k] [Algebra k M] {σ : M ≃ₐ[k] M}
    (hy : ∀ i, σ (y i) = y (g • i)) (hv : ∀ a, v' (σ a) = v a) :
    RatioTransport v v' y g := by
  constructor
  · intro i j
    simp only [ratioOrder,placeOrder,← hv,map_sub,map_one,map_pow,map_div₀,hy]
  · intro i j
    rw [← hv,map_sub,map_one,map_div₀,hy,hy]

variable (r : RatioTransport v v' y g)
include r

theorem row (i : Label) :
    {m : ℤ | ∃ j, i ≠ j ∧ ratioOrder v y i j = m} =
    {m : ℤ | ∃ j, g • i ≠ j ∧ ratioOrder v' y (g • i) j = m} := by
  ext m
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨g • j,(MulAction.injective g).ne hj,(r.orders i j).symm⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨l,rfl⟩ := MulAction.surjective g j
    exact ⟨l,fun he => hj (he ▸ rfl),r.orders i l⟩

theorem diag (h : BranchFiber y t p q s)
    (ht : ∀ i, v (t i) ≤ 1) (hv : SeparatedValues v t)
    (ht' : ∀ i, v' (t i) ≤ 1) (hv' : SeparatedValues v' t) :
    diagonalOrder v p q = diagonalOrder v' p q := by
  have he : {m : ℤ | ∃ i j, i ≠ j ∧ ratioOrder v y i j = m} =
      {m : ℤ | ∃ i j, i ≠ j ∧ ratioOrder v' y i j = m} := by
    ext m
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨g • i,Set.ext_iff.mp (r.row i) m |>.mp hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨l,rfl⟩ := MulAction.surjective g i
      exact ⟨l,Set.ext_iff.mp (r.row l) m |>.mpr hi⟩
  exact (h.max_all ht hv).unique (he.symm ▸ h.max_all ht' hv')

theorem mult (h : BranchFiber y t p q s)
    (ht : ∀ i, v (t i) ≤ 1) (hv : SeparatedValues v t)
    (ht' : ∀ i, v' (t i) ≤ 1) (hv' : SeparatedValues v' t) (i : Label) :
    fiberMult v p (t i) = fiberMult v' p (t (g • i)) := by
  have he := h.max_ratio ht hv i
  rw [r.row,r.diag h ht hv ht' hv'] at he
  have hh := he.unique (h.max_ratio ht' hv' (g • i))
  omega

end RatioTransport
end Septic

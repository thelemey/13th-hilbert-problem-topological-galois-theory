import Septic.FiberMinimum

/-! Записка 45, формула (3) и вторая часть (4).
Высота проективной семёрки через минимальные порядки координат.
В суммах достаточно конечного множества, на котором выполняются
указанные равенства для главных дивизоров. -/
namespace Septic
open Finset
open scoped WithZero
variable {ι M : Type} [Field M] {s : Finset ι} {v : ι → Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q c : M}

noncomputable def mapDegree (s : Finset ι) (v : ι → Valuation M ℤᵐ⁰) (p : M) : ℕ :=
  ∑ P ∈ s, poleOrder (v P) p

noncomputable def vectorHeight (s : Finset ι) (v : ι → Valuation M ℤᵐ⁰)
    (w : Label → M) : ℤ := -(∑ P ∈ s, commonOrder (v P) w)

theorem diagonal_order_sum (h : ∑ P ∈ s, placeOrder (v P) (p-q) = 0) :
    ∑ P ∈ s, diagonalOrder (v P) p q =
      (mapDegree s v p : ℤ) + mapDegree s v q := by
  simp only [diagonalOrder,sum_add_distrib,h,zero_add,mapDegree,Nat.cast_sum]

theorem BranchFiber.double_height (h : BranchFiber y t p q c)
    (ht : ∀ P ∈ s, ∀ i, v P (t i) ≤ 1) (hv : ∀ P ∈ s, SeparatedValues (v P) t)
    (hc : ∑ P ∈ s, placeOrder (v P) c = 0) :
    2 * vectorHeight s v (fiberVector y t q) =
      (mapDegree s v p : ℤ) + mapDegree s v q := by
  rw [vectorHeight,mul_neg,mul_sum]
  have he := sum_congr (s₁ := s) rfl (fun P hP => h.common_order (ht P hP) (hv P hP))
  rw [he,sum_sub_distrib,sum_sub_distrib,hc,mapDegree,mapDegree,Nat.cast_sum,Nat.cast_sum]
  ring

theorem fiber_degree {t₀ : M} (ht : ∀ P ∈ s, v P t₀ ≤ 1)
    (hc : ∑ P ∈ s, placeOrder (v P) (t₀-p) = 0) :
    ∑ P ∈ s, fiberMult (v P) p t₀ = mapDegree s v p := by
  apply Nat.cast_injective (R := ℤ)
  simp only [mapDegree,Nat.cast_sum]
  have he := sum_congr (s₁ := s) rfl (fun P hP => fiber_order (v P) (p := p) (ht P hP))
  rw [he,sum_add_distrib,hc,zero_add]

end Septic

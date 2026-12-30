import Septic.PriceSectionZeros

/-! Записка 58. §9. Степенные суммы и произведение координат при перестановках со скалярной подкруткой. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
variable {x : Fin 7 → D}
variable {H : Type} [Group H] [MulAction H (Point k D)]

/-- Разрешается общий скаляр единичного нормирования, в частности знак. -/
def SignedCoordinates (H : Type) [Group H] [MulAction H (Point k D)]
    (f : Valuation D ℤᵐ⁰ → ℤ) (x : Fin 7 → D) : Prop :=
  (∀ i, x i ∈ divisorSpace k f) ∧ (∀ g : H, ∀ w : Point k D, f (g • w).val = f w.val) ∧
  ∀ g : H, ∀ w : Point k D, ∃ (σ : D →+* D) (p : Equiv.Perm (Fin 7)) (c : D),
    (∀ a, (g • w).val a = w.val (σ a)) ∧ w.val c = 1 ∧ ∀ i, σ (x i) = c * x (p i)

theorem signed_sum [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hd : Degree k f m) (hs : SignedCoordinates (k:=k) H f x)
    (hz : ∑ i, x i ^ n ≠ 0) : Realized H (Point k D) (n*m) := by
  refine realizes h (hd.times n) hz (Submodule.sum_mem _ (fun i _ => series_pow (hs.1 i) n))
    (fun g w => by simp only [timesDiv,hs.2.1]) ?_
  intro g w
  obtain ⟨σ,p,c,hσ,hc,he⟩ := hs.2.2 g w
  rw [hσ,map_sum]
  simp only [map_pow,he,mul_pow,← mul_sum]
  rw [Equiv.sum_comp p (fun i => x i ^ n),map_mul,map_pow,hc,one_pow,one_mul]

theorem signed_product [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hd : Degree k f m) (hs : SignedCoordinates (k:=k) H f x)
    (hz : ∀ i, x i ≠ 0) : Realized H (Point k D) (7*m) := by
  have ht := series_prod hs.1
  rw [Fintype.card_fin] at ht
  refine realizes h (hd.times 7) (prod_ne_zero_iff.mpr (fun i _ => hz i)) ht
    (fun g w => by simp only [timesDiv,hs.2.1]) ?_
  intro g w
  obtain ⟨σ,p,c,hσ,hc,he⟩ := hs.2.2 g w
  rw [hσ,map_prod]
  simp only [he,prod_mul_distrib,prod_const]
  rw [Equiv.prod_comp p x,map_mul,map_pow,hc,one_pow,one_mul]

end Septic.Price

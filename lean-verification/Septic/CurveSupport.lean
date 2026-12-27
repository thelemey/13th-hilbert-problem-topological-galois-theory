import Septic.CurveProduct
import Septic.FiberDegree

/-! Записки 45–46. Один конечный набор мест для произвольного
конечного семейства функций. Сумма полюсов положительна у
непостоянной функции. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}

def Supported (F : Type) [Field F] [Algebra F M] (S : Finset (Valuation M ℤᵐ⁰)) (x : M) :=
  ∀ v, CurvePlace F v → placeOrder v x ≠ 0 → v ∈ S

structure CurveField (F M : Type) [Field F] [Field M] [Algebra F M] : Prop where
  fg : (⊤ : IntermediateField F M).FG
  trdeg : Algebra.trdeg F M = 1

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem CurveField.support (B : Finset M) :
    ∃ S : Finset (Valuation M ℤᵐ⁰), (∀ v ∈ S, CurvePlace F v) ∧ ∀ x ∈ B, Supported F S x := by
  classical
  choose T hT hs using curve_product h.fg h.trdeg
  refine ⟨B.biUnion T,?_,?_⟩
  · intro v hv
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hv
    exact ((hT a v).mp ha).1
  · intro a ha v hv hn
    exact mem_biUnion.mpr ⟨a,ha,(hT a v).mpr ⟨hv,hn⟩⟩

theorem CurveField.sum (hs : ∀ v ∈ S, CurvePlace F v) (hc : Supported F S x) :
    ∑ v ∈ S, placeOrder v x = 0 :=
  curve_product_on h.fg h.trdeg x hs hc

theorem CurveField.degree (hs : ∀ v ∈ S, CurvePlace F v) (hc : Supported F S x)
    (hx : Transcendental F x) : mapDegree S id x = Module.finrank F⟮x⟯ M := by
  obtain ⟨T,hT,ht⟩ := pole_divisor hx (finite_parameter h.fg h.trdeg hx)
  have he : T ⊆ S := by
    intro v hv
    obtain ⟨hv',hh⟩ := (hT v).mp hv
    exact hc v hv' hh.ne
  have hh : ∑ v ∈ T, poleOrder v x = ∑ v ∈ S, poleOrder v x := by
    apply sum_subset he
    intro v hv hn
    have hu : ¬ placeOrder v x < 0 := fun h₁ => hn ((hT v).mpr ⟨hs v hv,h₁⟩)
    unfold poleOrder
    omega
  apply Nat.cast_injective (R := ℤ)
  change ((∑ v ∈ S, poleOrder v x : ℕ) : ℤ) = _
  rw [← hh,Nat.cast_sum]
  have hz (v) (hv : v ∈ T) : (poleOrder v x : ℤ) = -placeOrder v x := by
    have hn := ((hT v).mp hv).2
    unfold poleOrder
    omega
  rw [sum_congr rfl hz,sum_neg_distrib,ht,neg_neg]

theorem CurveField.positive (hs : ∀ v ∈ S, CurvePlace F v) (hc : Supported F S x)
    (hx : Transcendental F x) : 0 < mapDegree S id x := by
  letI := finite_parameter h.fg h.trdeg hx
  rw [h.degree hs hc hx]
  exact Module.finrank_pos

end Septic

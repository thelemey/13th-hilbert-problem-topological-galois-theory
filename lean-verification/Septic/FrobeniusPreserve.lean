import Septic.FrobeniusIntrinsic

/-! Записка 54. §5. Локальная формула Картье сохраняет регулярность. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}
open KaehlerDifferential Ninety
open scoped KaehlerDifferential
variable {ω η : Ω[R⁄k]}
variable (h : CurveField k R) (hx : x ∉ pBase k R)

include h hx

theorem cartier_expansion (hd : d x = 1) {b : ℕ → R}
    (hb : d.liftKaehlerDifferential ω = ∑ i ∈ range 17, b i^17*x^i) :
    cartier h hx ω = b 16 • D k R x := by
  apply cartier_eq h hx
  rw [normalized_evaluation h hd ω,hb,show 17 = 16+1 from rfl,sum_range_succ,add_smul,
    lastTerm,add_sub_cancel_right,sum_smul]
  apply exact_sum
  intro i hi
  rw [mul_smul]
  exact (early_power k x (mem_range.mp hi)).scale (b i)

theorem cartier_regular (hr : Holomorphic ω) : Holomorphic (cartier h hx ω) := by
  intro d v hv
  let t := localParameter v
  have ht : t ∉ pBase k R := uniformizer_outside k hv.parameter
  obtain ⟨δ,hδ⟩ := normalized_derivation h ht
  obtain ⟨b,hb⟩ := decomposition h ht (δ.liftKaehlerDifferential ω)
  have he : v (δ.liftKaehlerDifferential ω) ≤ v (δ t) := hr δ v hv
  rw [hδ,map_one,hb] at he
  have hu : v (b 16) ≤ 1 := digits_integral hv.parameter he 16 (by decide)
  rw [cartier_independent h hx ht,cartier_expansion h ht hδ hb,map_smul,
    Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul]
  exact val_mul_bound hu le_rfl

end Septic.Frobenius

import Septic.CurveSupport
import Septic.OrderResidue

/-! Записки 45–46. Поле вычетов любого места над алгебраически
замкнутыми константами равно полю констант. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}

open Polynomial IsLocalRing

theorem CurvePlace.transcendental [IsAlgClosed F] (hv : CurvePlace F v)
    (hx : placeOrder v x ≠ 0) : Transcendental F x := by
  intro ha
  have hh : x ∈ algebraicClosure F M := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F M)] at hh
  obtain ⟨a,rfl⟩ := mem_bot.mp hh
  exact hx (hv.constant_order a)

theorem reduces_polynomial {V : ValuationSubring M} [Algebra F (Resid V)]
    (hc : ∀ a : F, Reduces V (algebraMap F M a) (algebraMap F (Resid V) a))
    {u : Resid V} (hx : Reduces V x u) (p : F[X]) :
    Reduces V (aeval x p) (aeval u p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    exact (hc a).mul (hx.pow n)

theorem CurveField.residue [IsAlgClosed F] (h : CurveField F M) (hv : CurvePlace F v)
    (hx : v x ≤ 1) : ∃ a : F, v (x-algebraMap F M a) < 1 := by
  let V := v.valuationSubring
  let j := (algebraMap F M).codRestrict V.toSubring hv.2
  letI : Algebra F (Resid V) := ((IsLocalRing.residue V).comp j).toAlgebra
  have hc (a : F) : Reduces V (algebraMap F M a) (algebraMap F (Resid V) a) := ⟨j a,rfl,rfl⟩
  let u := IsLocalRing.residue V ⟨x,hx⟩
  have hu : Reduces V x u := ⟨⟨x,hx⟩,rfl,rfl⟩
  by_cases ha : IsAlgebraic F u
  · have hh : u ∈ algebraicClosure F (Resid V) := mem_algebraicClosure_iff.mpr ha
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F (Resid V))] at hh
    obtain ⟨a,he⟩ := mem_bot.mp hh
    exact ⟨a,(hu.sub (hc a)).val_lt.mpr (sub_eq_zero.mpr he.symm)⟩
  have hp (p : F[X]) (hn : p ≠ 0) : v (aeval x p) = 1 :=
    (reduces_polynomial hc hu p).val_eq (fun he => ha ⟨p,hn,he⟩)
  have ht : Transcendental F x := by
    rintro ⟨p,hn,he⟩
    exact zero_ne_one (by simpa only [he,map_zero] using hp p hn : (0 : ℤᵐ⁰) = 1)
  letI := finite_parameter h.fg h.trdeg ht
  have hl (a : F⟮x⟯) : v (algebraMap F⟮x⟯ M a) ≤ 1 := by
    obtain ⟨p,q,he⟩ := (mem_adjoin_simple_iff F a.val).mp a.property
    change v a.val ≤ 1
    rw [he,v.map_div]
    by_cases hq : q = 0
    · simp [hq]
    rw [hp q hq,div_one]
    exact hv.integral_polynomial hx p
  obtain ⟨π,_,hπ⟩ := uniformizer_order hv.1
  have hh := order_nonneg v (integral_place hl (Algebra.IsIntegral.isIntegral (R := F⟮x⟯) π⁻¹))
  rw [inv_order,hπ] at hh
  omega

end Septic

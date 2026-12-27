import Septic.CanonicalDivisor
import Septic.Constants

/-! Записки 45–46. Независимость степени канонического дивизора
от взятого ненулевого дифференцирования. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {R : Subalgebra F M} {d : Derivation F M M} {π : M}
    {e : Derivation F M M}

theorem CanonicalSupport.enlarge {T : Finset (Valuation M ℤᵐ⁰)}
    (hs : CanonicalSupport d S) (ht : ∀ v ∈ T, CurvePlace F v) (he : S ⊆ T) :
    CanonicalSupport d T :=
  ⟨ht,fun v hv hn => he (hs.cover v hv hn)⟩

variable [CharZero M] (h : CurveField F M)
include h

theorem CurveField.derivation : ∃ d : Derivation F M M, d ≠ 0 := by
  obtain ⟨D,hD,_⟩ := exists_direction (⊥ : IntermediateField F M)
    (by rw [h.trdeg,trdeg_eq_zero]; exact zero_lt_one)
  exact ⟨D,hD⟩

variable [IsAlgClosed F] (hd : d ≠ 0) (he : e ≠ 0)
include hd he

theorem CurveField.derivation_ratio : ∃ a : M, a ≠ 0 ∧ e = a • d := by
  obtain ⟨x,hx,hn⟩ := moving_transcendental hd
  refine ⟨e x/d x,div_ne_zero (h.derivative_ne he hx) hn,?_⟩
  apply sub_eq_zero.mp
  by_contra hl
  exact h.derivative_ne hl hx (by
    rw [Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self])

theorem CurveField.degree_independent : canonicalDegree d = canonicalDegree e := by
  classical
  obtain ⟨a,ha,rfl⟩ := h.derivation_ratio hd he
  obtain ⟨S,hs⟩ := h.canonical_support hd
  obtain ⟨T,ht,_⟩ := curve_product h.fg h.trdeg a
  let U := S ∪ T
  have hu : ∀ v ∈ U, CurvePlace F v := by
    intro v hv
    rcases mem_union.mp hv with h₁|h₂
    · exact hs.valid v h₁
    · exact ((ht v).mp h₂).1
  have hc : Supported F U a := fun v hv hn => mem_union_right _ ((ht v).mpr ⟨hv,hn⟩)
  have heq (v) (hv : CurvePlace F v) :
      canonicalCoeff (a • d) v = canonicalCoeff d v - placeOrder v a := by
    rw [canonicalCoeff,canonicalCoeff,Derivation.smul_apply,smul_eq_mul,
      order_mul v ha (h.uniformizer_ne hv hv.parameter hd)]
    omega
  have hU := hs.enlarge hu (subset_union_left)
  have hv : CanonicalSupport (a • d) U := by
    refine ⟨hu,fun v hv hn => ?_⟩
    by_contra hout
    have hu' := not_ne_iff.mp (mt (hU.cover v hv) hout)
    have ha' := not_ne_iff.mp (mt (hc v hv) hout)
    exact hn (by rw [heq v hv,hu',ha',sub_zero])
  rw [hU.degree,hv.degree,sum_congr rfl (fun v hv => heq v (hu v hv)),
    sum_sub_distrib,h.sum hu hc,sub_zero]

end Septic

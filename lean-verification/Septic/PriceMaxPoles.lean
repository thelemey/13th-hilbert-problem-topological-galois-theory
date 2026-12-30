import Septic.PriceCurveSections
import Septic.PriceAvoid

/-! Записка 58. §2. Максимумы нормирований коэффициентов и один представитель дивизора полюсов. -/
namespace Septic.Price
open Finset Module IntermediateField MvPolynomial
open scoped Classical WithZero IntermediateField
variable {k D : Type} [Field k] [Field D] [Algebra k D] {z : D} {v : Valuation D ℤᵐ⁰}
    {S : Finset (Valuation D ℤᵐ⁰)} {A B : Valuation D ℤᵐ⁰ → ℕ}
variable {ι : Type} {p : MvPolynomial ι D} {m : MonomialOrder ι}

theorem max_poles [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hp : m.leadingCoeff p = 1) :
    ∃ z : D, ∀ w : Point k D, Size p w.val (max 1 (w.val z)) := by
  have hn := m.leadingCoeff_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  choose a ha using fun w : Point k D => peak_exists w.val m hn
  let d (w : Point k D) := w.val (coeff (a w) p)
  have hs (w : Point k D) : Size p w.val (d w) := ⟨(ha w).bound,_,rfl⟩
  have he (w : Point k D) : 1 ≤ d w := by
    have hh := (hs w).1 (m.degree p)
    rwa [show coeff (m.degree p) p = 1 from hp,map_one] at hh
  have hf : {w | 1 < d w}.Finite := by
    obtain ⟨T,_,ht⟩ := h.support (p.support.image fun i => coeff i p)
    have hT : {w : Point k D | w.val ∈ T}.Finite :=
      T.finite_toSet.preimage Subtype.val_injective.injOn
    apply hT.subset
    intro w hw
    have hm : a w ∈ p.support := mem_support_iff.mpr (w.val.ne_zero_iff.mp (ha w).nz)
    exact ht _ (mem_image_of_mem _ hm) w.val w.property (order_of_pole w.val (show 1 < w.val (coeff (a w) p) from hw)).ne
  obtain ⟨z,hz⟩ := reach (fun w : Point k D => w.val) point_bound d hs he hf
  exact ⟨z,fun w => by rw [hz];exact hs w⟩

end Septic.Price

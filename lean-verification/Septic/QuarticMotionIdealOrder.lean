import Septic.QuarticMotionIdealRatio
import Septic.QuarticMotionAllPieces

/-! Записка 62. §8. Критерий точного совпадения порядка в точке и порядка нормирования. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A : Subalgebra k M}
    {I : Ideal A} {e : A →ₐ[k] k} {R : IntermediateField k M}
    {h : M} {x y : A} {m n : ℕ}
variable {V : ValuationSubring M} {σ : R →+* Resid V}

theorem ChartSpans.order (ht : ChartSpans e R h)
    (hn : h ≠ 0) (hz : Reduces V h 0) (hs : ∀ a : R, Reduces V (a : M) (σ a))
    (hb : ∀ a : A, (a : M) ∈ V) (hi : ∀ a ∈ RingHom.ker e, (a : M) / h ∈ V)
    (x : A) (n : ℕ) :
    x ∈ RingHom.ker e ^ n ↔ (x : M) / h^n ∈ V := by
  refine ⟨ideal_ratio hb hi,?_⟩
  induction n with
  | zero =>
    intro _
    rw [pow_zero,Ideal.one_eq_top]
    trivial
  | succ n ih =>
    intro hx
    have hu := order_drop hn hz hx
    obtain ⟨a,z,hz',he⟩ := ht.all (ih (reduces_mem hu))
    have hv := order_drop hn hz (ideal_ratio hb hi hz')
    have hh := hu.sub hv
    rw [← sub_div,he,add_sub_cancel_right,mul_div_cancel_left₀ _ (pow_ne_zero _ hn),sub_zero] at hh
    have ha : a = 0 := σ.injective (((hs a).unique hh).trans (map_zero σ).symm)
    have hxe : x = z := Subtype.ext (by simpa [ha] using he)
    exact hxe.symm ▸ hz'

end Septic.QuarticMotion

import Septic.FrobeniusLocal
import Septic.FrobeniusCharts

/-! Записка 54. §5. Дифференциал dt/w регулярен в любом поле кривой над алгебраически замкнутыми константами. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}
variable {t w a b c : R}

theorem affine_bound (h : CurveField k R) (hv : CurvePlace k v) (d : Derivation k R R)
    (ht : v t ≤ 1) (hw : w ≠ 0) (hy : v (w^2) ≤ 1)
    (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : a*w^2+b*c = 1) (hd : 2*w*d w = c*d t) :
    v (d t / w) ≤ v (d (localParameter v)) := by
  have hw' : v w ≤ 1 := by
    rw [map_pow] at hy
    exact le_of_not_gt (fun hm => (one_lt_pow₀ hm (by decide : (2:ℕ) ≠ 0)).not_ge hy)
  have he : d t / w = a*(w*d t) + b*(2*d w) := by
    apply (div_eq_iff hw).mpr
    linear_combination -d t * hc - b * hd
  have h₂ : v (2:R) ≤ 1 := by simpa only [map_ofNat] using hv.2 (2:k)
  rw [he]
  exact v.map_add_le
    (val_mul_bound ha (val_mul_bound hw' (local_bound h hv hv.parameter d ht)))
    (val_mul_bound hb (val_mul_bound h₂ (local_bound h hv hv.parameter d hw')))

theorem at_finite (h : CurveField k R) (hv : CurvePlace k v) (d : Derivation k R R)
    (ht : v t ≤ 1) (hw : w ≠ 0) (hc : w^2 = cubic t) :
    v (d t / w) ≤ v (d (localParameter v)) := by
  have hb := bezout t
  rw [← hc] at hb
  let a : v.valuationSubring := ⟨t,ht⟩
  refine affine_bound h hv d ht hw ?_ ?_ ?_ hb (cubic_derivative d hc)
  · rw [hc,cubic]
    exact (7*a^3-5*a+2).property
  · exact (a+4).property
  · exact (-6*a^2-7*a-2).property

theorem at_origin (h : CurveField k R) (hv : CurvePlace k v) (d : Derivation k R R)
    (ht : v t ≤ 1) (hw : w ≠ 0) (hc : w^2 = revCubic t) :
    v (d t / w) ≤ v (d (localParameter v)) := by
  have hb := rev_bezout t
  rw [← hc] at hb
  let a : v.valuationSubring := ⟨t,ht⟩
  refine affine_bound h hv d ht hw ?_ ?_ ?_ hb (rev_derivative d hc)
  · rw [hc,revCubic]
    exact (7*a-5*a^3+2*a^4).property
  · exact (-5*a^2-4*a+5).property
  · exact (-3*a^3+5*a^2-5*a+5).property

theorem regular (h : CurveField k R) (d : Derivation k R R)
    (hw : w ≠ 0) (hc : w^2 = cubic t) : RegularForm d (d t / w) := by
  intro v hv
  rcases le_or_gt (v t) 1 with hm|hm
  · exact at_finite h hv d hm hw hc
  have ht : t ≠ 0 := fun he => by simp [he] at hm
  have hu : v t⁻¹ ≤ 1 := by rw [v.map_inv];exact inv_le_one_of_one_le₀ hm.le
  have hb := at_origin h hv d hu (div_ne_zero hw (pow_ne_zero 2 ht)) (rev_pair hc ht)
  rwa [rev_form d ht hw,v.map_neg] at hb

end Septic.Frobenius

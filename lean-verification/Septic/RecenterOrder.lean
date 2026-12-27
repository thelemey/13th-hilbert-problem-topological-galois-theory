import Septic.Recenter
import Septic.IntrinsicProfile

/-! Записка 45. Инвариантность каждого из 35 нормированных
порядков, суммы и критерия совпадения знаков при смене карты. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}
    {l z a b : M}

theorem inv_det {c x y' w : M} (ha : a-l ≠ 0) (hb : b-l ≠ 0) (hc : c-l ≠ 0) (hz : z ≠ 0) :
    signDet (recipAt l a) (recipAt l b) (recipAt l c)
        (x/((a-l)*z)) (y'/((b-l)*z)) (w/((c-l)*z)) =
      -(signDet a b c x y' w)/(((a-l)*(b-l)*(c-l))*z) := by
  rw [signDet,recip_sub ha hb,recip_sub hb hc,recip_sub hc ha,signDet]
  field_simp
  ring

namespace Recenter
variable (h : Recenter v y t p q s l z)
include h

theorem triple (T : LabelSet 3) :
    tripleOrder v (recipAt l ∘ t)
        (fiberVector (invRoots l z q y) (recipAt l ∘ t) (recipAt l q)) T =
      tripleOrder v t (fiberVector y t q) T := by
  rw [tripleOrder,h.finite.minimum,sub_zero,tripleOrder]
  let f := triLabels T
  have he : tripleSection (recipAt l ∘ t)
        (fiberVector (invRoots l z q y) (recipAt l ∘ t) (recipAt l q)) T =
      -tripleSection t (fiberVector y t q) T /
        (((t (f 0)-l)*(t (f 1)-l)*(t (f 2)-l))*z) := by
    simp only [tripleSection,inv_vector h.ht (chart_ne h.lq) h.nz,Function.comp_apply]
    exact inv_det (h.ht _) (h.ht _) (h.ht _) h.nz
  have hu : v ((t (f 0)-l)*(t (f 1)-l)*(t (f 2)-l)) = 1 := by
    rw [map_mul,map_mul,h.labels,h.labels,h.labels,one_mul,one_mul]
  have hn := mul_ne_zero (mul_ne_zero (h.ht (f 0)) (h.ht (f 1))) (h.ht (f 2))
  rw [he,order_div v (neg_ne_zero.mpr (h.section_ne T)) (mul_ne_zero hn h.nz),
    order_mul v hn h.nz,order_of_unit v hu,zero_add,h.order,placeOrder,v.map_neg,placeOrder]

theorem weight : tripleWeight v (recipAt l ∘ t)
        (fiberVector (invRoots l z q y) (recipAt l ∘ t) (recipAt l q)) =
      tripleWeight v t (fiberVector y t q) :=
  sum_congr rfl fun T _ => h.triple T

theorem intrinsic {d : SignProfile}
    (hi : IntrinsicProfile v (invRoots l z q y) (recipAt l ∘ t) (recipAt l p) d) :
    IntrinsicProfile v y t p d := by
  have hn := div_ne_zero (neg_ne_zero.mpr (chart_ne h.lq)) h.nz
  simpa only [IntrinsicProfile,h.mult,invRoots,mul_div_mul_left _ _ hn] using hi

end Recenter
end Septic

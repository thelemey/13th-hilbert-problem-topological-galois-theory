import Septic.ShortSmooth

/-! Записка 50. Производная кубического многочлена в конечном месте с нулевой ординатой. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}
variable {A B : F}
open InvariantForm

theorem val_short_unit [IsAlgClosed F] [CharZero M] (h : CurveField F M)
    (hv : CurvePlace F v) (hs : SmoothShort A B) (hx : v x ≤ 1) (hy : v y < 1)
    (he : y^2 = x^3+algebraMap F M A*x+algebraMap F M B) :
    v (3*x^2+algebraMap F M A) = 1 := by
  obtain ⟨c,hc⟩ := h.residue hv hx
  let j := algebraMap F M
  have hc' : v (j c) ≤ 1 := hv.2 c
  have ht : v (x^2 + x*j c + (j c)^2 + j A) ≤ 1 :=
    v.map_add_le (v.map_add_le (v.map_add_le (by rw [map_pow];exact pow_le_one₀ zero_le' hx)
      (by rw [map_mul];exact mul_le_one' hx hc')) (by rw [map_pow];exact pow_le_one₀ zero_le' hc'))
      (hv.2 A)
  have hz : c^3 + A*c + B = 0 := by
    by_contra hn
    have hh : v (j (c^3+A*c+B)) < 1 := by
      rw [map_add j,map_add j,map_mul j,map_pow j]
      have h' : (j c)^3+j A*j c+j B =
          y^2-(x^2+x*j c+(j c)^2+j A)*(x-j c) := by
        change y^2 = x^3+j A*x+j B at he
        rw [he]; ring
      rw [h']
      exact v.map_sub_lt (by rw [map_pow];exact pow_lt_one₀ zero_le' hy (by decide))
        ((val_mul_bound ht le_rfl).trans_lt hc)
    exact hh.ne (val_one_of_order ((map_ne_zero_iff j j.injective).mpr hn) (hv.constant_order _))
  have hu : v (j (3*c^2+A)) = 1 :=
    val_one_of_order ((map_ne_zero_iff j j.injective).mpr (hs c hz)) (hv.constant_order _)
  apply (v.map_eq_of_sub_lt (x := j (3*c^2+A)) (y := 3*x^2+j A) ?_).trans hu
  rw [hu,map_add,map_mul,map_pow,map_ofNat]
  have h₃ : v (3:M) ≤ 1 := by simpa only [map_ofNat] using hv.2 (3:F)
  rw [show 3*x^2+j A-(3*(j c)^2+j A) = 3*(x+j c)*(x-j c) by ring]
  exact (val_mul_bound (val_mul_bound h₃ (v.map_add_le hx hc')) le_rfl).trans_lt hc

end Septic.Descent

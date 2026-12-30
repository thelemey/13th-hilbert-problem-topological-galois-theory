import Septic.CurveIndexScaleValues
import Septic.CurveIndexSquareSums

/-! Записка 04. §6. Специализация знаков, граничных сумм и квадрик. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    {c : Array3 D}
open Threshold.Fano
variable {d : Array3 k}

theorem scale_neg {y u : D} {r s : k} (hr : Value w (a*y) r)
    (hs : Value w (a*u) s) (he : y = -u) : r = -s := by
  rw [he,mul_neg] at hr
  have hn := vsub (vzero w) hs
  rw [zero_sub,zero_sub] at hn
  exact Ninety.unique hr hn

theorem Values.signs (h : Values w a c d) (hc : SectionArray τ f c) : SignedArray d := by
  refine ⟨?_,fun i j l => scale_neg (h _ _ _) (h _ _ _) (hc.swap12 i j l),
    fun i j l => scale_neg (h _ _ _) (h _ _ _) (hc.swap23 i j l)⟩
  intro i j l hn
  have hh := h i j l
  rw [hc.repeats _ _ _ hn,mul_zero] at hh
  exact Ninety.unique hh (vzero w)

theorem Values.sum (h : Values w a c d) (hc : SectionArray τ f c) (j l : Label) :
    ∑ i, d i j l = 0 := by
  have hh := vsum univ (fun i => h i j l)
  rw [← mul_sum,hc.sum_zero,mul_zero] at hh
  exact Ninety.unique hh (vzero w)

theorem Values.star (h : Values w a c d) {i : Label} (hi : starSum c i = 0) :
    starSum d i = 0 := by
  have hh := vsum univ (fun j => vsum univ fun l => vpow (h i j l) 2)
  simp only [mul_pow,← mul_sum] at hh
  change Value w (a^2 * starSum c i) (starSum d i) at hh
  rw [hi,mul_zero] at hh
  exact Ninety.unique hh (vzero w)

theorem Values.plane (h : Values w a c d) {x : Planes} (hx : planeSum c x = 0) :
    planeSum d x = 0 := by
  have hh := vsum univ (fun i => vsum univ fun j => vpow (h i j (x.val.val i j)) 2)
  simp only [mul_pow,← mul_sum] at hh
  change Value w (a^2 * planeSum c x) (planeSum d x) at hh
  rw [hx,mul_zero] at hh
  exact Ninety.unique hh (vzero w)

end Septic.CurveIndex

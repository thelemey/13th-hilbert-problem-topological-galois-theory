import Septic.HasseAuxiliary

/-! Записка 55. §2, (3). Отождествление явного многочлена с квадратом Вандермонда любой нумерации корней. -/
namespace Septic.HasseWitt
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {t x : F} {z : Label → F}
    (hp : sevenPolynomial z = family t)

theorem scaled_triple {u v w : F} (hs : u+v+w = -(5*t)) (hu : u*v+u*w+v*w = 24*t^7)
    (hv : u*v*w = -(112*t^2)) :
    scaled t u * scaled t v * scaled t w = (4*t)^14 * disc t := by
  have he (x : F) : auxiliary t x = (x-u)*(x-v)*(x-w) := cubic_factor hs hu hv x
  rw [remainder t u (by simp [he]),remainder t v (by simp [he]),
    remainder t w (by simp [he]),triple_product,hs,hu,hv,disc_norm]

include hp

theorem closed_discriminant [IsAlgClosed F] (hn : 4*t ≠ 0) : delta z ^ 2 = disc t := by
  obtain ⟨u,v,w,hs,hu,hv⟩ := cubic_split (5*t) (24*t^7) (112*t^2)
  have he (x : F) : auxiliary t x = (x-u)*(x-v)*(x-w) := cubic_factor hs hu hv x
  have hh := auxiliary_product hp
  simp only [he,prod_mul_distrib,scaled_product hp hn] at hh
  apply mul_left_cancel₀ (pow_ne_zero 14 hn)
  rw [← scaled_triple hs hu hv]
  linear_combination hh

set_option maxHeartbeats 800000 in
theorem discriminant (hn : 4*t ≠ 0) : delta z ^ 2 = disc t := by
  let j := algebraMap F (AlgebraicClosure F)
  have he : sevenPolynomial (j ∘ z) = family (j t) := by
    have hu := congrArg (Polynomial.map j) hp
    simpa only [sevenPolynomial,pointsPolynomial,Polynomial.map_prod,Polynomial.map_sub,
      map_X,map_C,family,septic,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_mul,Polynomial.map_one,map_pow,Function.comp_apply] using hu
  have ht : 4*j t ≠ 0 := by
    simpa only [map_mul,map_ofNat,map_zero] using j.injective.ne hn
  apply j.injective
  rw [map_pow,map_delta,closed_discriminant he ht]
  simp only [disc,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]

end Septic.HasseWitt

import Septic.QuadraticNormal
import Septic.CommonRatio

/-! Записка 41, §8. Нормальная форма произвольного нетривиального
частного двух квадратичных многочленов. Квадратичный член
знаменателя устраняется переменой координаты в цели. -/
namespace Septic
open IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω] [IsAlgClosed Ω]
    {E : IntermediateField k Ω} {x z a b c d e f : Ω}

theorem linear_denominator (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (hd : d ∈ E) (he : e ∈ E) (hz : z ∉ E) (hq : d*x+e ≠ 0)
    (hr : z = (a*x^2+b*x+c)/(d*x+e)) : AfterSquareRoot E x z := by
  by_cases hn : d = 0
  · apply OneSquare.ready
    apply polynomial_normal (E.div_mem ha he) (E.div_mem hb he) (E.div_mem hc he) hz
    rw [hr,hn,zero_mul,zero_add,add_div,add_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  let A := a/d^2
  let B := b/d-2*e*A
  let C := c-b/d*e+A*e^2
  have hd2 : d^2 ∈ E := by rw [sq]; exact E.mul_mem hd hd
  have he2 : e^2 ∈ E := by rw [sq]; exact E.mul_mem he he
  have ha' : A ∈ E := E.div_mem ha hd2
  have hb' : B ∈ E := E.sub_mem (E.div_mem hb hd) (E.mul_mem (E.mul_mem (by simp) he) ha')
  have hc' : C ∈ E := E.add_mem (E.sub_mem hc (E.mul_mem (E.div_mem hb hd) he)) (E.mul_mem ha' he2)
  apply AfterSquareRoot.left (Mobius.affine hd he hn x)
  apply laurent_normal ha' hb' hc' hz
  rw [hr,div_eq_iff hq,add_mul,div_mul_cancel₀ _ hq]
  unfold C B A
  field_simp
  ring

theorem quadratic_denominator (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (hd : d ∈ E) (he : e ∈ E) (hf : f ∈ E) (hz : z ∉ E)
    (hq : d*x^2+e*x+f ≠ 0) (hr : z = (a*x^2+b*x+c)/(d*x^2+e*x+f)) :
    AfterSquareRoot E x z := by
  by_cases hn : d = 0
  · rw [hn,zero_mul,zero_add] at hq hr
    exact linear_denominator ha hb hc he hf hz hq hr
  let t := a/d
  let u := b-t*e
  let v := c-t*f
  have ht : t ∈ E := E.div_mem ha hd
  have hu : u ∈ E := E.sub_mem hb (E.mul_mem ht he)
  have hv : v ∈ E := E.sub_mem hc (E.mul_mem ht hf)
  have hn' : z-t ≠ 0 := sub_ne_zero.mpr (fun h => hz (h.symm ▸ ht))
  have hh : (z-t)*(d*x^2+e*x+f) = u*x+v := by
    have hg := (eq_div_iff hq).mp hr
    have htd : t*d = a := div_mul_cancel₀ _ hn
    unfold u v
    linear_combination hg - x^2*htd
  have hp : u*x+v ≠ 0 := hh ▸ mul_ne_zero hn' hq
  have hz' : (z-t)⁻¹ ∉ E := by
    intro hm
    have hmem := E.add_mem (E.inv_mem hm) ht
    rw [inv_inv,sub_add_cancel] at hmem
    exact hz hmem
  have hy : (z-t)⁻¹ = (d*x^2+e*x+f)/(u*x+v) := by
    rw [eq_div_iff hp,← hh,inv_mul_cancel_left₀ hn']
  have hm := linear_denominator hd he hf hu hv hz' hp hy
  apply hm.right
  have h := (Mobius.reciprocal E (inv_ne_zero hn')).trans (Mobius.shift ht _)
  rwa [inv_inv,sub_add_cancel] at h

theorem rational_normal (hz : z ∉ E) (h : RatioIn (quadPlane E x) z) :
    AfterSquareRoot E x z := by
  obtain ⟨q,hq,hn,hp⟩ := h
  obtain ⟨c,b,a,he⟩ := (mem_three_span E _ _ _ _).mp hp
  obtain ⟨f,e,d,hf⟩ := (mem_three_span E _ _ _ _).mp hq
  have hy : (d : Ω)*x^2+(e : Ω)*x+f = q := by
    change q = (f : Ω)*1+(e : Ω)*x+(d : Ω)*x^2 at hf
    linear_combination -hf
  apply quadratic_denominator a.property b.property c.property d.property e.property f.property hz
  · rwa [hy]
  · rw [hy,eq_div_iff hn]
    change q*z = (c : Ω)*1+(b : Ω)*x+(a : Ω)*x^2 at he
    linear_combination he

end Septic

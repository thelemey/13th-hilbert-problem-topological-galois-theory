import Septic.TensorDifference

/-! Записка 44, §9. Знаменатели должны быть регулярными элементами.
Одной ненулевости недостаточно, пока целостность кольца не доказана. -/
namespace Septic
variable {A R : Type} [CommRing A] [CommRing R] {j : A →+* R} {x y : R}

def RegularFraction (j : A →+* R) (x : R) : Prop :=
  ∃ a b, j b ∈ nonZeroDivisors R ∧ x*j b = j a

namespace RegularFraction

theorem image (j : A →+* R) (a : A) : RegularFraction j (j a) :=
  ⟨a,1,by rw [map_one];exact one_mem _, by rw [map_one,mul_one]⟩

theorem add (h : RegularFraction j x) (h' : RegularFraction j y) : RegularFraction j (x+y) := by
  obtain ⟨a,b,hb,ha⟩ := h
  obtain ⟨c,d,hd,hc⟩ := h'
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_mem hb hd,?_⟩
  rw [map_mul,map_add,map_mul,map_mul]
  linear_combination j d*ha + j b*hc

theorem mul (h : RegularFraction j x) (h' : RegularFraction j y) : RegularFraction j (x*y) := by
  obtain ⟨a,b,hb,ha⟩ := h
  obtain ⟨c,d,hd,hc⟩ := h'
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_mem hb hd,?_⟩
  rw [map_mul,map_mul,mul_mul_mul_comm,ha,hc]

theorem invert (h : RegularFraction j x) (he : x*y = 1) : RegularFraction j y := by
  obtain ⟨a,b,hb,ha⟩ := h
  have hx : x ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_iff_right.mpr fun r hr => ?_
    have hh := congrArg (· * y) hr
    simpa only [mul_assoc,he,mul_one,zero_mul] using hh
  refine ⟨b,a,by rw [← ha];exact mul_mem hx hb,?_⟩
  rw [← ha,← mul_assoc,mul_comm y,he,one_mul]

theorem ne_numerator (hx : x ≠ 0) {a b : A} (hb : j b ∈ nonZeroDivisors R)
    (ha : x*j b = j a) : a ≠ 0 :=
  fun hz => hx ((mem_nonZeroDivisors_iff_right.mp hb) _ (by rw [ha,hz,map_zero]))

theorem domain [IsDomain A] [Nontrivial R] (hj : Function.Injective j)
    (h : ∀ x, RegularFraction j x) : IsDomain R := by
  have he (x y : R) (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
    obtain ⟨a,b,hb,ha⟩ := h x
    obtain ⟨c,d,hd,hc⟩ := h y
    intro hz
    apply mul_ne_zero (ne_numerator hx hb ha) (ne_numerator hy hd hc)
    apply hj
    rw [map_mul,← ha,← hc,mul_mul_mul_comm,hz,zero_mul,map_zero]
  letI : NoZeroDivisors R :=
    ⟨fun hz => or_iff_not_imp_left.mpr fun hx => by_contra fun hy => he _ _ hx hy hz⟩
  exact NoZeroDivisors.to_isDomain _

end RegularFraction
end Septic

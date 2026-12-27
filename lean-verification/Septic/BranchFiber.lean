import Septic.FiniteBranchFrame
import Septic.SquareOrbit

/-! Записка 45, §§2–3. Две функции p и q и общий множитель
для всех семи квадратов. -/
namespace Septic
open IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y t : Label → M}
    {p q s : M}

structure BranchFiber (y t : Label → M) (p q s : M) : Prop where
  inj : Function.Injective t
  distinct : p ≠ q
  scale : s ≠ 0
  left : ∀ i, t i-p ≠ 0
  right : ∀ i, t i-q ≠ 0
  square : ∀ i, y i ^ 2 = s * moving p q (t i)

theorem orbit_nonzero (r : Realizes k y) (hi : Function.Injective y) (i : Label) : y i ≠ 0 := by
  intro he
  have hh (j : Label) : y j = 0 := by
    obtain ⟨g,hg⟩ := moveLabel i j
    obtain ⟨σ,hσ⟩ := r g
    rw [← hg,← hσ,he,map_zero]
  exact (by decide : (0 : Label) ≠ 1) (hi ((hh 0).trans (hh 1).symm))

private theorem frame_terms {a b c d t x : M} (h : (c*x+d)*t = a*x+b)
    (hn : a*d-b*c ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≠ 0) :
    t-b/d ≠ 0 ∧ t-a/c ≠ 0 ∧ x = (-d/c)*moving (b/d) (a/c) t := by
  have h₁ : (t-b/d)*d*(c*x+d) = (a*d-b*c)*x := by
    field_simp
    linear_combination d*h
  have h₂ : (t-a/c)*c*(c*x+d) = -(a*d-b*c) := by
    field_simp
    linear_combination c*h
  have ht : t-a/c ≠ 0 := left_ne_zero_of_mul
    (left_ne_zero_of_mul (h₂.symm ▸ neg_ne_zero.mpr hn : (t-a/c)*c*(c*x+d) ≠ 0))
  refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul
    (h₁.symm ▸ mul_ne_zero hn hx : (t-b/d)*d*(c*x+d) ≠ 0)),ht,?_⟩
  rw [moving,← mul_div_assoc,eq_div_iff ht]
  field_simp
  linear_combination h

theorem branch_fiber [CharZero k] (r : Realizes k y) (hi : Function.Injective y) :
    ∃ (t : Label → M) (p q s : M), (∀ i, t i ∈ crossField k (fun j => y j ^ 2)) ∧
      BranchFiber y t p q s := by
  obtain ⟨t,a,b,c,d,hm,ht,hn,hc,hd,he⟩ := finite_branch_frame k (square_injective r hi)
  have hh (i : Label) := frame_terms (he i) hn hc hd (pow_ne_zero _ (orbit_nonzero r hi i))
  refine ⟨t,b/d,a/c,-d/c,hm,ht,?_,div_ne_zero (neg_ne_zero.mpr hd) hc,
    fun i => (hh i).1,fun i => (hh i).2.1,fun i => (hh i).2.2⟩
  intro h
  exact hn (sub_eq_zero.mpr ((div_eq_div_iff hd hc).mp h).symm)

end Septic

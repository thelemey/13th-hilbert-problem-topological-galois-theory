import Septic.DiagramFour
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Записка 47, §2. Два общих значения ветвления. На цели выбираются
две независимые линейные формы. Нулевые дискриминанты их прообразов
приводят к двум графикам без требования рациональности координат. -/
namespace Septic.DiagramDoubleGraph

variable {N : Type} [Field N]
abbrev Binary (N : Type) := Fin 3 → N
def ev (p : Binary N) (x y : N) := p 2*x^2 + p 1*x*y + p 0*y^2
def disc (p : Binary N) := p 1^2 - 4*p 0*p 2
def free (p q : Binary N) : Prop :=
  ∀ x y, ev p x y = 0 → ev q x y = 0 → x = 0 ∧ y = 0
def combine (a b : N) (p q : Binary N) : Binary N := fun i => a*p i + b*q i

theorem ev_combine (a b : N) (p q : Binary N) (x y : N) :
    ev (combine a b p q) x y = a*ev p x y + b*ev q x y := by
  unfold ev combine
  ring

theorem free_change {p q : Binary N} (h : free p q) (L : Arrow N) :
    free (combine L.a L.b p q) (combine L.c L.d p q) := by
  intro x y he hf
  rw [ev_combine] at he hf
  apply h
  · apply mul_left_cancel₀ L.det
    rw [mul_zero]
    linear_combination L.d*he - L.b*hf
  · apply mul_left_cancel₀ L.det
    rw [mul_zero]
    linear_combination L.a*hf - L.c*he

variable [CharZero N] [IsAlgClosed N]

theorem square_binary {p : Binary N} (h : disc p = 0) :
    ∃ a b : N, ∀ x y, ev p x y = (a*x+b*y)^2 := by
  unfold disc at h
  by_cases hp : p 2 = 0
  · have hb : p 1 = 0 := by simpa [hp] using h
    obtain ⟨b,hb'⟩ := IsAlgClosed.exists_pow_nat_eq (p 0) (by decide : 0 < 2)
    refine ⟨0,b,fun x y => ?_⟩
    simp [ev,hp,hb,mul_pow,hb']
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (p 2) (by decide : 0 < 2)
  have hn : a ≠ 0 := fun he => hp (by rw [← ha,he]; norm_num)
  have hn₂ : 2*a ≠ 0 := mul_ne_zero (by norm_num) hn
  let b := p 1/(2*a)
  have hb : b*(2*a) = p 1 := div_mul_cancel₀ _ hn₂
  have hb' : b^2 = p 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn₂)
    rw [← mul_pow,hb,mul_pow,ha]
    linear_combination h
  refine ⟨a,b,fun x y => ?_⟩
  unfold ev
  rw [← ha,← hb,← hb']
  ring

def marked (L : Arrow N) (p q : Binary N) :=
  free p q ∧ disc (combine L.a L.b p q) = 0 ∧ disc (combine L.c L.d p q) = 0

theorem coordinates {L : Arrow N} {p q : Binary N} (h : marked L p q) :
    ∃ R : Arrow N, ∀ x,
      L.a*ev p x 1+L.b*ev q x 1 = (R.a*x+R.b)^2 ∧
      L.c*ev p x 1+L.d*ev q x 1 = (R.c*x+R.d)^2 := by
  obtain ⟨a,b,hu⟩ := square_binary h.2.1
  obtain ⟨c,d,hv⟩ := square_binary h.2.2
  have hn := free_change h.1 L
  have hd : a*d-b*c ≠ 0 := by
    intro he
    have hz : a*d+b*(-c) = 0 := by linear_combination he
    have hc := hn d (-c) (by rw [hu,hz]; ring)
      (by rw [hv]; ring)
    have ha := hn b (-a) (by rw [hu]; ring)
      (by rw [hv,hc.1,neg_eq_zero.mp hc.2]; ring)
    have ht := hn 1 0 (by rw [hu,ha.1,neg_eq_zero.mp ha.2]; ring)
      (by rw [hv,hc.1,neg_eq_zero.mp hc.2]; ring)
    exact one_ne_zero ht.1
  refine ⟨⟨a,b,c,d,hd⟩,fun x => ?_⟩
  have hs := hu x 1
  have ht := hv x 1
  rw [ev_combine,mul_one] at hs ht
  exact ⟨hs,ht⟩

def line (R S : Arrow N) : Arrow N where
  a := R.c*S.b-R.a*S.d
  b := R.d*S.b-R.b*S.d
  c := R.a*S.c-R.c*S.a
  d := R.b*S.c-R.d*S.a
  det := by
    intro h
    apply mul_ne_zero R.det S.det
    linear_combination h

def flip (S : Arrow N) : Arrow N where
  a := -S.a
  b := -S.b
  c := S.c
  d := S.d
  det := by
    intro h
    apply S.det
    linear_combination -h

omit [CharZero N] [IsAlgClosed N] in
theorem line_graph (R S : Arrow N) (x t : N) :
    OnGraph (line R S) x t ↔
      (R.a*x+R.b)*(S.c*t+S.d) = (R.c*x+R.d)*(S.a*t+S.b) := by
  simp only [OnGraph,line,Algebra.algebraMap_self_apply]
  constructor <;> intro he <;> linear_combination he

theorem two_graphs {L : Arrow N} {p q u v : Binary N}
    (h : marked L p q) (k : marked L u v) :
    ∃ f g : Arrow N, ∀ x t,
      ev p x 1*ev v t 1 = ev q x 1*ev u t 1 ↔ OnGraph f x t ∨ OnGraph g x t := by
  obtain ⟨R,hr⟩ := coordinates h
  obtain ⟨S,hs⟩ := coordinates k
  refine ⟨line R S,line R (flip S),fun x t => ?_⟩
  have he :
      (L.a*L.d-L.b*L.c)*(ev p x 1*ev v t 1-ev q x 1*ev u t 1) =
      ((R.a*x+R.b)*(S.c*t+S.d))^2-((R.c*x+R.d)*(S.a*t+S.b))^2 := by
    rw [mul_pow,mul_pow,← (hr x).1,← (hs t).2,← (hr x).2,← (hs t).1]
    ring
  rw [← sub_eq_zero,← mul_eq_zero_iff_left L.det,he,sq_sub_sq,mul_eq_zero,
    sub_eq_zero,add_eq_zero_iff_eq_neg,line_graph,line_graph]
  simp only [flip,neg_mul,← neg_add,mul_neg]
  exact or_comm

variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {π : A7 ≃* (M ≃ₐ[E] M)} {x t : Label → M}

theorem shared (k : Type) [Field k] [Algebra k M] (j : M →+* N)
    (hx : PermutesSeven π x) (ht : PermutesSeven π t)
    (hi : Function.Injective x) (hj : Function.Injective t)
    {L : Arrow N} {p q u v : Binary N} (hp : marked L p q) (hu : marked L u v)
    (h : ∀ i, ev p (j (x i)) 1*ev v (j (t i)) 1 =
              ev q (j (x i)) 1*ev u (j (t i)) 1) :
    crossRank k t = crossRank k x := by
  obtain ⟨f,g,hfg⟩ := two_graphs hp hu
  exact geometric k j hx ht hi hj f g (fun i => (hfg _ _).mp (h i))

end Septic.DiagramDoubleGraph

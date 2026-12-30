import Septic.CrossRank
import Septic.SlotAction
import Septic.PolynomialCriterion

/-! Записка 47, §2. После разметки двух графиков они задаются
двумя дробно-линейными уравнениями над полем с сохранённой группой.
Одну метку можно переносить, не выбирая график заново. -/
namespace Septic.DiagramDoubleGraph
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {π : A7 ≃* (M ≃ₐ[E] M)} {x t : Label → M}

structure Arrow (E : Type) [Field E] where
  a : E
  b : E
  c : E
  d : E
  det : a*d-b*c ≠ 0

def OnGraph (f : Arrow E) (x y : M) : Prop :=
  (algebraMap E M f.c*x+algebraMap E M f.d)*y =
    algebraMap E M f.a*x+algebraMap E M f.b

theorem transport (hx : PermutesSeven π x) (ht : PermutesSeven π t)
    {f : Arrow E} {i : Label} (hi : OnGraph f (x i) (t i)) (j : Label) :
    OnGraph f (x j) (t j) := by
  obtain ⟨g,hg⟩ := moveLabel i j
  unfold OnGraph at *
  have he := congrArg (π g) hi
  rwa [map_mul,map_add,map_mul,map_add,map_mul,
      AlgEquiv.commutes,AlgEquiv.commutes,AlgEquiv.commutes,AlgEquiv.commutes,hx,ht,hg] at he

theorem rank (k : Type) [Field k] [Algebra k M] {f : Arrow E}
    (h : ∀ i, OnGraph f (x i) (t i)) : crossRank k t = crossRank k x := by
  let a := algebraMap E M f.a
  let b := algebraMap E M f.b
  let c := algebraMap E M f.c
  let d := algebraMap E M f.d
  have hd : a*d-b*c ≠ 0 := by
    have he := (map_ne_zero (algebraMap E M)).mpr f.det
    rwa [map_sub,map_mul,map_mul] at he
  have he (i : Label) : (c*x i+d)*t i = a*x i+b := h i
  have hn (i : Label) : c*x i+d ≠ 0 := by
    intro hz
    have hz' : a*x i+b = 0 := by rw [← he i,hz,zero_mul]
    apply hd
    calc
      _ = a*(c*x i+d) - c*(a*x i+b) := by ring
      _ = 0 := by rw [hz,hz',mul_zero,mul_zero,sub_self]
  have hf : t = fractional a b c d ∘ x := by
    funext i
    exact (eq_div_iff (hn i)).mpr ((mul_comm _ _).trans (he i))
  have hs : normalized t = normalized x := by
    rw [hf]
    exact funext fun i => cross_fractional hd hn i 0 1 2
  unfold crossRank crossField
  rw [hs]

/-- При разных рангах даже одна пара не может лежать ни на одном
из двух графиков с коэффициентами в E. -/
theorem excluded {k : Type} [Field k] [Algebra k M]
    (hx : PermutesSeven π x) (ht : PermutesSeven π t)
    (hr : crossRank k t ≠ crossRank k x) (f g : Arrow E) (i : Label) :
    ¬ (OnGraph f (x i) (t i) ∨ OnGraph g (x i) (t i)) := by
  rintro (h|h) <;> exact hr (rank k (transport hx ht h))

end Septic.DiagramDoubleGraph

import Septic.DiagramDoubleGraph
import Mathlib.Tactic.FinCases

/-! Записка 47, §2. Исключение двух графиков даже без разметки над
базой. На одном из графиков есть четыре метки. Достаточно перенести
равенство одного двойного отношения, определённого над исходным полем. -/
namespace Septic.DiagramDoubleGraph
open MulAction

theorem four_of_seven (p q : Label → Prop) (h : ∀ i, p i ∨ q i) :
    ∃ s : Fin 4 ↪ Label, (∀ j, p (s j)) ∨ (∀ j, q (s j)) := by
  classical
  have pick (A : Finset Label) (ha : 4 ≤ A.card) :
      ∃ s : Fin 4 ↪ Label, ∀ j, s j ∈ A := by
    obtain ⟨f⟩ : Nonempty (Fin 4 ↪ A) :=
      Function.Embedding.nonempty_of_card_le (by simpa using ha)
    exact ⟨⟨fun i => (f i).val,fun _ _ he => f.injective (Subtype.ext he)⟩,
      fun i => (f i).property⟩
  have hc := (Finset.univ : Finset Label).filter_card_add_filter_neg_card_eq_card p
  rw [Finset.card_univ,show Fintype.card Label = 7 by decide] at hc
  by_cases hp : 4 ≤ (Finset.univ.filter p).card
  · obtain ⟨s,hs⟩ := pick _ hp
    exact ⟨s,Or.inl fun j => (Finset.mem_filter.mp (hs j)).2⟩
  obtain ⟨s,hs⟩ := pick (Finset.univ.filter fun i => ¬ p i) (by omega)
  exact ⟨s,Or.inr fun j => (h _).resolve_left (Finset.mem_filter.mp (hs j)).2⟩

variable {E M N : Type} [Field E] [Field M] [Field N] [Algebra E M]
    {π : A7 ≃* (M ≃ₐ[E] M)} {x t : Label → M}

def ratio (x : Label → M) (s : Fin 4 ↪ Label) :=
  cross x (s 0) (s 1) (s 2) (s 3)

theorem graph_four (j : M →+* N) (f : Arrow N) (s : Fin 4 ↪ Label)
    (h : ∀ i, OnGraph f (j (x (s i))) (j (t (s i)))) :
    ratio t s = ratio x s := by
  let r : Label → Fin 4 := ![0,1,2,3,0,0,0]
  let X := fun i => j (x (s (r i)))
  let T := fun i => j (t (s (r i)))
  have he (i : Label) : (f.c*X i+f.d)*T i = f.a*X i+f.b := h (r i)
  have hn (i : Label) : f.c*X i+f.d ≠ 0 := by
    intro hz
    have hz' : f.a*X i+f.b = 0 := by rw [← he i,hz,zero_mul]
    apply f.det
    calc
      _ = f.a*(f.c*X i+f.d) - f.c*(f.a*X i+f.b) := by ring
      _ = 0 := by rw [hz,hz',mul_zero,mul_zero,sub_self]
  have hf : T = fractional f.a f.b f.c f.d ∘ X := funext fun i =>
    (eq_div_iff (hn i)).mpr ((mul_comm _ _).trans (he i))
  have hr : cross T 0 1 2 3 = cross X 0 1 2 3 := by
    rw [hf]
    exact cross_fractional f.det hn 0 1 2 3
  apply j.injective
  simp only [ratio,cross,map_div₀,map_mul,map_sub]
  exact hr

theorem transport_four (hx : PermutesSeven π x) (ht : PermutesSeven π t)
    {s : Fin 4 ↪ Label} (hr : ratio t s = ratio x s) (v : Fin 4 ↪ Label) :
    ratio t v = ratio x v := by
  letI : IsMultiplyPretransitive A7 Label (Nat.card Label - 2) :=
    AlternatingGroup.isMultiplyPretransitive Label
  letI : IsMultiplyPretransitive A7 Label 4 :=
    isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label]) (Nat.sub_le _ _)
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq A7 s v
  unfold PermutesSeven at hx ht
  have hh := congrArg (π g) hr
  simp only [ratio,cross,map_div₀,map_mul,map_sub,hx,ht] at hh
  exact hh

theorem normalized_four (h : ∀ v, ratio t v = ratio x v)
    (hi : Function.Injective x) (hj : Function.Injective t) :
    normalized t = normalized x := by
  funext i
  by_cases ha : i = 0
  · simp [normalized,cross,ha]
  by_cases hb : i = 1
  · have one (y : Label → M) (hy : Function.Injective y) :
        normalized y 1 = 1 := by
      unfold normalized cross
      rw [mul_comm (y 1 - y 0),div_self]
      exact mul_ne_zero (sub_ne_zero.mpr (hy.ne (by decide)))
        (sub_ne_zero.mpr (hy.ne (by decide)))
    rw [hb,one t hj,one x hi]
  by_cases hc : i = 2
  · simp [normalized,cross,hc]
  let v : Fin 4 ↪ Label := ⟨![i,0,1,2],by
    intro l m
    fin_cases l <;> fin_cases m <;>
      simp [ha,hb,hc,Ne.symm ha,Ne.symm hb,Ne.symm hc]⟩
  exact h v

/-- Коэффициенты графиков могут лежать даже в расширении, на котором
действия группы нет. -/
theorem geometric (k : Type) [Field k] [Algebra k M] (j : M →+* N)
    (hx : PermutesSeven π x) (ht : PermutesSeven π t)
    (hi : Function.Injective x) (hj : Function.Injective t)
    (f g : Arrow N)
    (h : ∀ i, OnGraph f (j (x i)) (j (t i)) ∨ OnGraph g (j (x i)) (j (t i))) :
    crossRank k t = crossRank k x := by
  obtain ⟨s,hs⟩ := four_of_seven _ _ h
  have he : ratio t s = ratio x s := by
    rcases hs with hf|hg
    · exact graph_four j f s hf
    · exact graph_four j g s hg
  unfold crossRank crossField
  rw [normalized_four (transport_four hx ht he) hi hj]

end Septic.DiagramDoubleGraph

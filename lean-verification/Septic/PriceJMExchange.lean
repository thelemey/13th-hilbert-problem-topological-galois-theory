import Septic.PriceJMWeights
import Mathlib.Tactic.Module

/-! Записка 58. §8. Перестановка соседних значений и исключительный случай. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
    {s : ℕ → Module.End k V} {n i j : ℕ} {c : ℕ → k}

def exchange {α : Type} (c : ℕ → α) (i : ℕ) (j : ℕ) : α :=
  if j = i then c (i+1) else if j = i+1 then c i else c j

theorem Joint.exchange (hv : Joint s n c v) (h : Chain s n) (hi : i+1 < n) :
    Joint s n (JM.exchange c i) ((c (i+1) - c i) • s i v - v) := by
  intro j hj
  rw [map_sub,map_smul,hv j hj,JM.exchange]
  split
  · subst j
    rw [hv.left h hi]
    module
  split
  · subst j
    rw [hv.right h hi]
    module
  rw [hv.other h hi hj (by assumption) (by assumption)]
  module

theorem Joint.fixed (hv : Joint s n c v) (h : Chain s n) (hi : i+1 < n)
    (hf : ¬ Weight s n (JM.exchange c i)) : s i v = (c (i+1) - c i) • v := by
  have he : (c (i+1) - c i) • s i v - v = 0 := by
    by_contra hn
    exact hf ⟨_,hn,hv.exchange h hi⟩
  have ht := congrArg (s i) (sub_eq_zero.mp he)
  rw [map_smul,← Module.End.mul_apply,h.sq i hi,Module.End.one_apply] at ht
  exact ht.symm

theorem Weight.step (hw : Weight s n c) (h : Chain s n) (hi : i+1 < n)
    (hf : ¬ Weight s n (JM.exchange c i)) :
    c (i+1) = c i + 1 ∨ c (i+1) = c i - 1 := by
  obtain ⟨v,hn,hv⟩ := hw
  have he : ((c (i+1) - c i) ^ 2 - 1) • v = 0 := by
    rw [sub_smul,one_smul,pow_two,mul_smul,← hv.fixed h hi hf,
      ← map_smul,← hv.fixed h hi hf,← Module.End.mul_apply,h.sq i hi,Module.End.one_apply,
      sub_self]
  rcases sq_eq_one_iff.mp (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hn)) with hu|hu
  · exact Or.inl (by rw [add_comm (c i)];exact sub_eq_iff_eq_add.mp hu)
  exact Or.inr (by rw [sub_eq_add_neg,add_comm (c i)];exact sub_eq_iff_eq_add.mp hu)

end JM

end Septic.Price

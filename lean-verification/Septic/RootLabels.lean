import Septic.RootMotion
import Mathlib.Tactic.ComputeDegree

/-! Записка 39, §1. Сепарабельность и нумерация всех корней.
Используется дифференцирование по свободному коэффициенту c при X. -/
namespace Septic
open Polynomial

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

noncomputable def septic (a b c : Ω) : Polynomial Ω :=
  X^7 + C a * X^3 + C b * X^2 + C c * X + 1

theorem degree_septic (a b c : Ω) : (septic a b c).natDegree = 7 := by
  unfold septic
  compute_degree!

theorem eval_septic (a b c z : Ω) : aeval z (septic a b c) = f a b c z := by
  simp [septic,f]

theorem eval_septic_derivative (a b c z : Ω) :
    aeval z (derivative (septic a b c)) = fx a b c z := by
  simp [septic,fx]
  ring

structure RootLabels (a b c : Ω) (x : Label → Ω) : Prop where
  inj : Function.Injective x
  roots : ∀ i, f a b c (x i) = 0
  all : ∀ z, f a b c z = 0 → ∃ i, x i = z

variable [CharZero Ω] [IsAlgClosed Ω] {a b c : Ω}

theorem separable_septic (h : AlgebraicIndependent k ![a,b,c]) :
    (septic a b c).Separable := by
  obtain ⟨d,hd⟩ := coordinates_of_independent h
  have h₂ : d 2 a = 0 ∧ d 2 b = 0 ∧ d 2 c = 1 := by
    simpa using And.intro (hd 0 2) (And.intro (hd 1 2) (hd 2 2))
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).mpr
  intro z
  rw [eval_septic,eval_septic_derivative]
  exact or_iff_not_imp_left.mpr fun hn => simple_of_direction _ h₂ (not_not.mp hn)

theorem exists_labels (h : AlgebraicIndependent k ![a,b,c]) :
    ∃ x : Label → Ω, RootLabels a b c x := by
  classical
  let p := septic a b c
  have hd : p.natDegree = 7 := degree_septic _ _ _
  have hn : p ≠ 0 := by intro he; simp [he] at hd
  have hc : Fintype.card (p.rootSet Ω) = 7 :=
    (card_rootSet_eq_natDegree (separable_septic h) (IsAlgClosed.splits_codomain _)).trans hd
  let e := (Fintype.equivFinOfCardEq hc).symm
  have hm (z : Ω) : z ∈ p.rootSet Ω ↔ f a b c z = 0 := by
    rw [mem_rootSet_of_ne hn,eval_septic]
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
    fun i => (hm _).mp (e i).property,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := e.surjective (⟨z,(hm z).mpr hz⟩ : p.rootSet Ω)
  exact ⟨i,congrArg Subtype.val hi⟩

end Septic

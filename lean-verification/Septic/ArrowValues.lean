import Septic.TargetChange
import Septic.QuadraticMap

/-! Записка 50. Лемма 2. Совместные значения двух дробей задают диаграмму, а смена цели сохраняет конфигурацию. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {z w : Label → M} {L R : Fin 3 → Vec M} {B C : Presentation M}

def Values (L : Fin 3 → Vec M) (t z : Label → M) : Prop :=
  ∀ i, quad (Prod.snd ∘ L) (t i) ≠ 0 ∧
    quad (Prod.snd ∘ L) (t i) * z i = quad (Prod.fst ∘ L) (t i)

theorem values_of_quad (h : QuadMap t z) : ∃ L, Values L t z := by
  obtain ⟨a,b,c,d,e,f,hn,he⟩ := h
  refine ⟨![(c,f),(b,e),(a,d)],fun i => ?_⟩
  simp [quad]
  constructor
  · simpa only [add_comm,add_assoc,add_left_comm] using hn i
  linear_combination he i

theorem Values.independent (h : Values L t z) (hi : Function.Injective z) :
    ∃ i j, area (L i) (L j) ≠ 0 := by
  by_contra! hz
  let T : Presentation M := ⟨L,L⟩
  have he : T.matrix = 0 := funext fun i => funext fun j => hz i j
  have hh := T.equation (t 0) (t 1)
  rw [he,show atPair (0 : Form M) (t 0) (t 1) = 0 by simp [atPair,quad,specialize,transpose]] at hh
  have hh' : quad (Prod.fst ∘ L) (t 0) * quad (Prod.snd ∘ L) (t 1) -
      quad (Prod.snd ∘ L) (t 0) * quad (Prod.fst ∘ L) (t 1) = 0 := hh.symm
  rw [← (h 0).2,← (h 1).2] at hh'
  apply hi.ne (show (0:Label) ≠ 1 by decide)
  apply mul_left_cancel₀ (mul_ne_zero (h 0).1 (h 1).1)
  linear_combination hh'

theorem Values.through (hl : Values B.l t z) (hr : Values B.r u z)
    (hi : Function.Injective z) : B.Through t u := by
  refine ⟨hl.independent hi,hr.independent hi,fun i => ?_⟩
  rw [← (hl i).2,← (hr i).2]
  ring

theorem Values.change (h : Values L t z) (h' : Values R t w)
    {a b c d f : M} (hd : a*d-b*c ≠ 0)
    (he : ∀ i, transform a b c d (L i) = f • R i) : ProjectivePair z w := by
  refine ⟨a,b,c,d,hd,fun i => ?_⟩
  have h₁ (j) := congrArg Prod.fst (he j)
  have h₂ (j) := congrArg Prod.snd (he j)
  have hz := (h i).2
  have hw := (h' i).2
  apply mul_left_cancel₀ (h i).1
  simp only [transform,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,quad,Function.comp_apply] at *
  linear_combination (c*w i-a)*hz + f*hw +
    w i*(h₂ 0 + t i*h₂ 1 + (t i)^2*h₂ 2) - h₁ 0 - t i*h₁ 1 - (t i)^2*h₁ 2

theorem Values.same_target (h : Values B.l t z) (h' : Values C.l t w)
    (he : B.SameTarget C) : ProjectivePair z w := by
  obtain ⟨_,_,_,_,_,_,hd,_,_,hl,_⟩ := he
  exact h.change h' hd hl

end Septic.Descent

import Septic.ArrowIntersection

/-! Записка 50. Лемма 2. Исключительное значение общей квадрики встречается не более одного раза. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {z w : Label → M} {L R : Fin 3 → Vec M} {B C : Presentation M}

def denominator (L : Fin 3 → Vec M) (x : M) := quad (Prod.snd ∘ L) x

theorem few_exceptions (hz : Function.Injective z) {v : Vec M} (hv : v ≠ 0) :
    ∃ s : Finset Label, 6 ≤ s.card ∧ ∀ i ∈ s, area v (z i,1) ≠ 0 := by
  by_cases hh : ∃ i, area v (z i,1) = 0
  · obtain ⟨i,hi⟩ := hh
    refine ⟨univ.erase i,by rw [card_erase_of_mem (mem_univ i),card_univ]; decide,?_⟩
    intro k hk he
    have hu : v.2 ≠ 0 := by
      intro hn
      exact hv (Prod.ext (by simpa [area,hn] using hi) hn)
    apply (mem_erase.mp hk).1
    apply hz
    apply mul_left_cancel₀ hu
    simp only [area,mul_one] at hi he
    linear_combination hi-he
  exact ⟨univ,by decide,fun i _ he => hh ⟨i,he⟩⟩

theorem Values.linear (h : Values L t z) (v : Vec M) (i : Label) :
    area v (vector L (t i)) = denominator L (t i)*area v (z i,1) := by
  rw [h.vector_eq,area_smul,denominator]

theorem same_scale (h₁ : Values B.l t z) (h₂ : Values B.r u z)
    (h₃ : Values C.l t w) (h₄ : Values C.r u w)
    {a b : M} (ha : meet B.r C.r = a • meet B.l C.l)
    (hb : meet C.r B.r = b • meet C.l B.l) (i : Label)
    (hi : area (meet C.l B.l) (z i,1) ≠ 0) :
    a * denominator C.r (u i) * denominator B.l (t i) =
      b * denominator B.r (u i) * denominator C.l (t i) := by
  have he := meet_eval B.l C.l (t i)
  have he' := meet_eval B.r C.r (u i)
  rw [h₃.linear,h₁.linear] at he
  rw [ha,hb,smul_area,smul_area,h₄.linear,h₂.linear] at he'
  apply mul_right_cancel₀ hi
  linear_combination a * denominator C.r (u i) * he - denominator C.l (t i) * he'

end Septic.Descent

import Septic.ArrowValues

/-! Записка 50. Лемма 2. Общая квадрика двух стрелок через их миноры. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {z w : Label → M} {L R : Fin 3 → Vec M} {B C : Presentation M}

def meet (L R : Fin 3 → Vec M) : Vec M :=
  area (L 1) (L 2) • R 0 + area (L 2) (L 0) • R 1 + area (L 0) (L 1) • R 2

def vector (L : Fin 3 → Vec M) (x : M) : Vec M :=
  (quad (Prod.fst ∘ L) x,quad (Prod.snd ∘ L) x)

theorem Values.vector_eq (h : Values L t z) (i) :
    vector L (t i) = quad (Prod.snd ∘ L) (t i) • (z i,1) := by
  ext <;> simp [vector,(h i).2]

theorem meet_identity (L R : Fin 3 → Vec M) (i : Fin 3) :
    area (meet L R) (R i) + area (meet R L) (L i) = 0 := by
  fin_cases i <;> simp [meet,area] <;> ring

theorem meet_eval (L R : Fin 3 → Vec M) (x : M) :
    area (meet L R) (vector R x) + area (meet R L) (vector L x) = 0 := by
  have he (i) := meet_identity L R i
  simp only [vector,quad,area,Function.comp_apply] at *
  linear_combination he 0 + x*he 1 + x^2*he 2

set_option maxHeartbeats 1400000 in
theorem meet_vanish (h : meet L R = 0) (i j k : Fin 3) :
    changeFrame (L i) (L j) (R i) (R j) (L k) = area (L i) (L j) • R k := by
  have hp := congrArg Prod.fst h
  have hq := congrArg Prod.snd h
  simp [meet,area] at hp hq
  have cases₃ : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases₃ i with rfl|rfl|rfl <;> rcases cases₃ j with rfl|rfl|rfl <;>
    rcases cases₃ k with rfl|rfl|rfl <;>
    ext <;> simp only [changeFrame,area,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;>
    first | ring1 | linear_combination hp | linear_combination -hp |
      linear_combination hq | linear_combination -hq

theorem projective_of_meet (h : Values L t z) (h' : Values R t w)
    (hi : Function.Injective z) (hi' : Function.Injective w) (hm : meet L R = 0) :
    ProjectivePair z w := by
  obtain ⟨i,j,hij⟩ := h.independent hi
  obtain ⟨m,n,hmn⟩ := h'.independent hi'
  have hn : area (R i) (R j) ≠ 0 := by
    have hh := changeFrame_area (L i) (L j) (R i) (R j) (L m) (L n)
    rw [meet_vanish hm,meet_vanish hm,smul_area,area_smul] at hh
    intro he
    rw [he,mul_zero,zero_mul] at hh
    exact mul_ne_zero hij (mul_ne_zero hij hmn) hh
  obtain ⟨a,b,c,d,he,hu⟩ := changeFrame_matrix (L i) (L j) (R i) (R j)
  exact h.change h' (he.symm ▸ mul_ne_zero hij hn) (fun k => (hu _).trans (meet_vanish hm i j k))

end Septic.Descent

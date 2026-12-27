import Septic.PencilComplete
import Septic.BranchDisjoint

/-! Записка 47, §2. Пара однородных дробей задаёт матрицу
нулевого определителя. Смена координаты цели и масштабы двух
пар коэффициентов дают пропорциональные матрицы. -/
namespace Septic.Diagram
variable {M : Type} [Field M]

abbrev Vec (M : Type) := M × M
def area (u v : Vec M) := u.1*v.2-u.2*v.1
def transform (a b c d : M) (u : Vec M) : Vec M := (a*u.1+b*u.2,c*u.1+d*u.2)

structure Presentation (M : Type) where
  l : Fin 3 → Vec M
  r : Fin 3 → Vec M

namespace Presentation

def matrix (B : Presentation M) : Form M := fun i j => area (B.l i) (B.r j)

def Through (B : Presentation M) (x t : Label → M) : Prop :=
  (∃ i j, area (B.l i) (B.l j) ≠ 0) ∧ (∃ i j, area (B.r i) (B.r j) ≠ 0) ∧
  ∀ i, quad (Prod.fst ∘ B.l) (x i) * quad (Prod.snd ∘ B.r) (t i) =
    quad (Prod.snd ∘ B.l) (x i) * quad (Prod.fst ∘ B.r) (t i)

def SameTarget (B C : Presentation M) : Prop :=
  ∃ a b c d f g : M, a*d-b*c ≠ 0 ∧ f ≠ 0 ∧ g ≠ 0 ∧
    (∀ i, transform a b c d (B.l i) = f • C.l i) ∧
    (∀ i, transform a b c d (B.r i) = g • C.r i)

variable {B C : Presentation M} {x t : Label → M}

theorem minor (B : Presentation M) (i j m n : Fin 3) :
    B.matrix i m * B.matrix j n - B.matrix i n * B.matrix j m =
    area (B.l i) (B.l j) * area (B.r m) (B.r n) := by
  simp only [matrix,area]
  ring

theorem Through.nonzero (h : B.Through x t) : B.matrix ≠ 0 := by
  obtain ⟨⟨i,j,hi⟩,⟨m,n,hm⟩,_⟩ := h
  intro he
  have hh := B.minor i j m n
  rw [he] at hh
  exact mul_ne_zero hi hm (by simpa using hh.symm)

theorem determinant_zero (B : Presentation M) : determinant B.matrix = 0 := by
  simp [matrix,area,determinant,normal]
  ring

theorem equation (B : Presentation M) (x t : M) :
    atPair B.matrix x t =
      quad (Prod.fst ∘ B.l) x * quad (Prod.snd ∘ B.r) t -
      quad (Prod.snd ∘ B.l) x * quad (Prod.fst ∘ B.r) t := by
  simp [atPair,quad,specialize,transpose,matrix,area]
  ring

theorem Through.points (h : B.Through x t) (i) : atPair B.matrix (x i) (t i) = 0 := by
  rw [equation,h.2.2,sub_self]

theorem SameTarget.scaled (h : B.SameTarget C) : Scaled B.matrix C.matrix := by
  obtain ⟨a,b,c,d,f,g,hn,hf,hg,hl,hr⟩ := h
  refine ⟨f*g/(a*d-b*c),div_ne_zero (mul_ne_zero hf hg) hn,fun i j => ?_⟩
  have he : area (transform a b c d (B.l i)) (transform a b c d (B.r j)) =
      (a*d-b*c)*B.matrix i j := by simp [area,transform,matrix]; ring
  rw [hl,hr] at he
  rw [div_mul_eq_mul_div,eq_div_iff hn,mul_comm,← he]
  simp [matrix,area]
  ring

end Presentation
end Septic.Diagram

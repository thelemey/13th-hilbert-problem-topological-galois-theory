import Septic.SurfaceIsotropic

/-! Записка 23, §5. Применение условия на столбцы к координатам
Плюккера системы 15. -/
namespace Septic.SurfaceIsotropic
open Lean.Grind
variable {F : Type} [Field F]

def sparse (a b : F) : V F := fun i =>
  if i = 0 then a else if i = 1 then b else 0

theorem sparse_dot (p : V F) (a b : F) :
    dot p (sparse a b) = p 0*a+p 1*b := by
  have hh (i : Fin 7) (h : i ≠ 0) (k : i ≠ 1) : sparse a b i = 0 := by
    simp [sparse,h,k]
  unfold dot
  rw [hh 2 (by decide) (by decide),hh 3 (by decide) (by decide),
    hh 4 (by decide) (by decide),hh 5 (by decide) (by decide),hh 6 (by decide) (by decide)]
  rw [show sparse a b 0 = a by rfl,show sparse a b 1 = b by rfl]
  grind

theorem onto (p q : V F) (h : q 0*p 1-p 0*q 1 ≠ 0) (x : Pair F) :
    ∃ w, coeff p q w = x := by
  let D := q 0*p 1-p 0*q 1
  have hh : D*D⁻¹ = 1 := by unfold D; grind
  let a := (p 1*x.1+q 1*x.2)*D⁻¹
  let b := -(p 0*x.1+q 0*x.2)*D⁻¹
  refine ⟨sparse a b,?_⟩
  unfold coeff
  rw [sparse_dot,sparse_dot]
  apply Prod.ext
  · change q 0*a+q 1*b = x.1
    calc
      _ = (D*D⁻¹)*x.1 := by unfold a b D; clear h hh; grind
      _ = _ := by rw [hh]; grind
  · change -(p 0*a+p 1*b) = x.2
    calc
      _ = (D*D⁻¹)*x.2 := by unfold a b D; clear h hh; grind
      _ = _ := by rw [hh]; grind

def sq (p : V F) : V F := fun i => (p i)^2
def entry (p : V F) (i j : Fin 7) := p i*p j*(p i-p j)
def regular (p : V F) := p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 ≠ p 1

theorem square_onto {p : V F} (h : regular p) (x : Pair F) :
    ∃ w, coeff p (sq p) w = x := by
  apply onto
  intro he
  have H : p 0*p 1*(p 0-p 1) = 0 := by unfold sq at he; grind
  have hn : p 0*p 1 ≠ 0 := fun h' => h.2.1 ((Field.of_mul_eq_zero h').resolve_left h.1)
  have he' := (Field.of_mul_eq_zero H).resolve_left hn
  exact h.2.2 (by grind)

theorem action (p w : V F) (i : Fin 7) :
    col p (sq p) w i = -dot (entry p i) w := by
  unfold col mix coeff
  simp only [dot,entry,sq]
  grind

theorem from_entries (x y z : V F) (a b : F)
    (h : ∀ i j, entry z i j = a*entry x i j + b*entry y i j) (w : V F) :
    col z (sq z) w = mix (col x (sq x) w) (col y (sq y) w) a b := by
  funext i
  unfold mix
  rw [action,action,action]
  unfold dot
  simp only [h]
  grind

theorem four_products {x y z : V F} {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (h₂ : (2:F) ≠ 0)
    (hx : iso x (sq x)) (hy : iso y (sq y)) (hz : iso z (sq z))
    (ix : regular x) (iy : regular y)
    (h : ∀ i j, entry z i j = a*entry x i j + b*entry y i j) :
    dot x y = 0 ∧ dot x (sq y) = 0 ∧ dot (sq x) y = 0 ∧ dot (sq x) (sq y) = 0 :=
  isotropic _ _ _ _ _ _ a b ha hb h₂ hx hy hz
    (square_onto ix) (square_onto iy) (from_entries x y z a b h)

end Septic.SurfaceIsotropic

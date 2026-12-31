/-! Записка 23, §5. На прямой Плюккера из трёх изотропных
плоскостей первые две ортогональны друг другу. Доказательство
через минор порядка два смешанной матрицы скалярных произведений. -/
namespace Septic.SurfaceIsotropic
open Lean.Grind
variable {F I : Type} [Field F]

abbrev Pair (F : Type) := F × F

def det (x y : Pair F) := x.1*y.2-x.2*y.1
def form (r s t u : F) (x y : Pair F) :=
  x.1*(r*y.1+s*y.2)+x.2*(t*y.1+u*y.2)

theorem minor (r s t u : F) (a b c d : Pair F) :
    form r s t u a c * form r s t u b d - form r s t u a d * form r s t u b c =
      det a b * det c d * (r*u-s*t) := by
  unfold det form
  grind

/-- Столбцы двух кососимметрических матриц в базисах своих плоскостей.
Вычислению на первом базисном векторе соответствует пара (0,0),(s,-r). -/
theorem orthogonal (r s t u : F) (A B : I → Pair F)
    (ha : ∀ x, ∃ i, A i = x) (hb : ∀ x, ∃ i, B i = x)
    (hp : ∃ i, A i = (0,0) ∧ B i = (s,-r))
    (h : ∀ i j, form r s t u (A i) (B j)+form r s t u (A j) (B i) = 0)
    (hd : ∀ i, form r s t u (A i) (B i) = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 := by
  have hn : r*u-s*t = 0 := by
    obtain ⟨i,hi,hi'⟩ := hp
    obtain ⟨j,hj⟩ := ha (0,1)
    have he := h j i
    rw [hi,hi',hj] at he
    simp only [form] at he
    grind
  have hz (x y : Pair F) : form r s t u x y = 0 := by
    obtain ⟨i,rfl⟩ := ha x
    obtain ⟨j,rfl⟩ := hb y
    have hh := minor r s t u (A i) (A j) (B i) (B j)
    rw [hd,hd,hn] at hh
    have h' := h i j
    have he : form r s t u (A i) (B j)*form r s t u (A i) (B j) = 0 := by grind
    exact (Field.of_mul_eq_zero he).elim id id
  have h₁ := hz (1,0) (1,0)
  have h₂ := hz (1,0) (0,1)
  have h₃ := hz (0,1) (1,0)
  have h₄ := hz (0,1) (0,1)
  simp only [form] at h₁ h₂ h₃ h₄
  exact ⟨by grind,by grind,by grind,by grind⟩

abbrev V (F : Type) := Fin 7 → F
def dot (p q : V F) :=
  p 0*q 0+p 1*q 1+p 2*q 2+p 3*q 3+p 4*q 4+p 5*q 5+p 6*q 6
def mix (p q : V F) (a b : F) : V F := fun i => a*p i+b*q i
def iso (p q : V F) := dot p p = 0 ∧ dot p q = 0 ∧ dot q q = 0
def coeff (p q w : V F) : Pair F := (dot q w,-dot p w)
def col (p q w : V F) := mix p q (coeff p q w).1 (coeff p q w).2

theorem symmetry (p q : V F) : dot p q = dot q p := by
  unfold dot
  grind

theorem mixed (p q r s : V F) (a b c d : F) :
    dot (mix p q a b) (mix r s c d) = a*c*dot p r + a*d*dot p s +
      b*c*dot q r + b*d*dot q s := by
  unfold dot mix
  grind

theorem columns (p q r s w z : V F) :
    dot (col p q w) (col r s z) =
      form (dot p r) (dot p s) (dot q r) (dot q s) (coeff p q w) (coeff r s z) := by
  unfold col form
  rw [mixed]
  grind

theorem zero (p q : V F) (h : iso p q) (w z : V F) :
    dot (col p q w) (col p q z) = 0 := by
  rw [columns,symmetry q p,h.1,h.2.1,h.2.2]
  unfold form
  grind

theorem isotropic (p q r s m n : V F) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (h₂ : (2:F) ≠ 0)
    (hp : iso p q) (hr : iso r s) (hm : iso m n)
    (h₁ : ∀ x, ∃ w, coeff p q w = x) (h₃ : ∀ x, ∃ w, coeff r s w = x)
    (he : ∀ w, col m n w = mix (col p q w) (col r s w) a b) :
    dot p r = 0 ∧ dot p s = 0 ∧ dot q r = 0 ∧ dot q s = 0 := by
  have h (w z : V F) :
      form (dot p r) (dot p s) (dot q r) (dot q s) (coeff p q w) (coeff r s z) +
      form (dot p r) (dot p s) (dot q r) (dot q s) (coeff p q z) (coeff r s w) = 0 := by
    rw [← columns,← columns]
    have hz := zero m n hm w z
    rw [he,he,mixed,zero p q hp,zero r s hr,symmetry (col r s w) (col p q z)] at hz
    have hz' : a*b*(dot (col p q w) (col r s z)+dot (col p q z) (col r s w)) = 0 := by grind
    have hn : a*b ≠ 0 := fun h' => hb ((Field.of_mul_eq_zero h').resolve_left ha)
    exact (Field.of_mul_eq_zero hz').resolve_left hn
  refine orthogonal _ _ _ _ _ _ h₁ h₃ ⟨p,?_,?_⟩ h ?_
  · unfold coeff
    rw [symmetry q p,hp.1,hp.2.1]
    exact Prod.ext rfl (by grind)
  · unfold coeff
    rw [symmetry s p,symmetry r p]
  · intro w
    have hw := h w w
    have aux (x : F) (hx : x+x = 0) : x = 0 :=
      (Field.of_mul_eq_zero (show 2*x = 0 by grind)).resolve_left h₂
    exact aux _ hw

end Septic.SurfaceIsotropic

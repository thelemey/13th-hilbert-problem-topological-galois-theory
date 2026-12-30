import Septic.QuarticMotionSpecialization

/-! Записка 62. §4. Миноры с нормировкой по двум меткам. Инвариантность отношений и их специализация. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable {Y Z p' : Label → M} {r : constants D →+* Resid V}

/-- Минор матрицы из строк 1, Y, Z в столбцах 0,1,l при Y₀ = 0, Y₁ = 1. -/
noncomputable def minor (Y Z : Label → M) (l : Label) : M :=
  Z l - Z 0 - (Z 1 - Z 0) * Y l

theorem special_minor (hr : Preserves D V r) (hy : ∀ l, D (Y l) = 0)
    (hp : ∀ l, Specializes r (Z l) (p' l)) (l : Label) :
    Specializes r (minor Y Z l) (minor Y p' l) :=
  ((hp l).sub (hp 0)).sub (((hp 1).sub (hp 0)).mul (hr.fixed (hy l)))

def Stable (D : Derivation k M M) (Y Z : Label → M) : Prop :=
  ∃ a b c : M, ∀ l, D (Z l) = a * Y l + b * Z l + c

theorem Stable.minors (h : Stable D Y Z) (h₀ : Y 0 = 0) (h₁ : Y 1 = 1)
    (hy : ∀ l, D (Y l) = 0) (i j : Label) :
    D (minor Y Z i / minor Y Z j) = 0 := by
  obtain ⟨a,b,c,h⟩ := h
  have he (l : Label) : D (minor Y Z l) = b * minor Y Z l := by
    simp only [minor,map_sub,D.leibniz,smul_eq_mul,h,hy,h₀,h₁]
    ring
  rw [D.leibniz_div,he,he,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

theorem BasePoint.transfer (hp : BasePoint D Z p') (hy : ∀ l, D (Y l) = 0)
    (ha : D a = 0) (he : minor Y Z i = a * minor Y Z j) :
    minor Y p' i = a * minor Y p' j := by
  obtain ⟨_,_,V,r,hr,ht⟩ := hp
  have hh := special_minor hr hy ht i
  rw [he] at hh
  exact hh.unique ((hr.fixed ha).mul (special_minor hr hy ht j))

theorem BasePoint.nonzero (hp : BasePoint D Z p') (hy : ∀ l, D (Y l) = 0)
    (he : p' 0 = p' 1) (hi : p' i ≠ p' 0) : minor Y Z i ≠ 0 := by
  obtain ⟨_,_,V,r,hr,ht⟩ := hp
  intro hz
  have hh := special_minor hr hy ht i
  rw [hz] at hh
  have ht' := hh.unique (hr.fixed (map_zero D))
  rw [minor,← he,sub_self,zero_mul,sub_zero] at ht'
  exact hi (sub_eq_zero.mp ht')

end Septic.QuarticMotion

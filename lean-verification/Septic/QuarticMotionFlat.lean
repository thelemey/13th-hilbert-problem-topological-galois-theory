import Septic.QuarticMotionFirst
import Septic.MotionsNormalize

/-! Записка 62. §5. Критерий постоянства отношений через аффинную скорость. -/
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

def Flat (D : Derivation k M M) (Y : Label → M) : Prop :=
  ∃ r t : M, ∀ l, D (Y l) = r * Y l + t

theorem Flat.ratios (h : Flat D Y) (i j l : Label) : D (normed Y i j l) = 0 := by
  obtain ⟨r,t,h⟩ := h
  simp only [normed,D.leibniz_div,map_sub,h,smul_eq_mul]
  ring

theorem flat_of_ratios (hj : Y j ≠ Y i) (hs : ∀ l, D (normed Y i j l) = 0) : Flat D Y := by
  let c := Y j - Y i
  have hn : c ≠ 0 := sub_ne_zero.mpr hj
  refine ⟨D c / c,D (Y i) - D c / c * Y i,fun l => ?_⟩
  have hh : Y l = normed Y i j l * c + Y i :=
    (sub_eq_iff_eq_add.mp (div_mul_cancel₀ _ hn).symm)
  conv_lhs => rw [hh]
  rw [map_add,D.leibniz,hs,smul_zero,add_zero,smul_eq_mul]
  change ((Y l - Y i) / c) * D c + D (Y i) = _
  ring

theorem Flat.second (h : Flat D (values x P)) (hp : P.natDegree ≤ 4) :
    Second D x P := by
  obtain ⟨r,t,h⟩ := h
  have hh (s v : M) : (C s * P + C v).natDegree ≤ 4 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hp) (by simp))
  refine ⟨hp,C r * P + C t,⟨hh r t,_,hh (D r+r*r) (D t+r*t),?_⟩,?_⟩
  · intro l
    simp only [values,eval_add,eval_mul,eval_C,map_add,D.leibniz,smul_eq_mul,
      show D (eval (x l) P) = r * eval (x l) P + t from h l]
    ring
  intro l
  simpa only [values,eval_add,eval_mul,eval_C] using h l

end Septic.QuarticMotion

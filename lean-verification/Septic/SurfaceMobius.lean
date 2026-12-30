import Septic.SurfaceAffine

/-! Записка 23, §7. Совпадение двойных отношений даёт либо аффинную
замену, либо (u-xᵢ)(yᵢ-v)=w с одной и той же ненулевой константой. -/
namespace Septic.SurfaceCubics
open Lean.Grind
abbrev Seven := Fin 7
variable {F : Type} [Field F] {x y z : Seven → F} {u v : F}

theorem completion (i : Seven) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    ∃ e f g : Seven, [0,1,2,i,e,f,g].Nodup := by
  have H : ∀ i : Seven, i ≠ 0 → i ≠ 1 → i ≠ 2 →
      ∃ e f g : Seven, [0,1,2,i,e,f,g].Nodup := by decide +kernel
  exact H i h0 h1 h2

theorem four_eq (h2 : (2:F) ≠ 0) (hc : (-49*28:F) ≠ 0)
    (hx : Centered x) (hy : Centered y) (hn : ∀ i, x i ≠ 0)
    (hi : ∀ i j, x i = x j → i = j) (hj : ∀ i j, y i = y j → i = j)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : Mixed x y z u v) (i : Seven) :
    pair x 0 1 2 i*pair y 0 2 1 i = pair x 0 2 1 i*pair y 0 1 2 i := by
  by_cases h0 : i = 0
  · subst i; unfold pair; grind
  by_cases h1 : i = 1
  · subst i; unfold pair; grind
  by_cases h2' : i = 2
  · subst i; unfold pair; grind
  obtain ⟨e,f,g,hh⟩ := completion i h0 h1 h2'
  exact all_ratios h2 hc hx hy hn hi hj hu hv h hh

theorem solve (a b : F) (ha : a ≠ 0) : ∃ t, a*t = b := by
  refine ⟨a⁻¹*b,?_⟩
  rw [← Semiring.mul_assoc,show a*a⁻¹ = 1 by grind]
  grind

theorem cancel {a b c : F} (h : a ≠ 0) (he : a*b = a*c) : b = c := by
  have hh : a*(b-c) = 0 := by grind
  have := (Field.of_mul_eq_zero hh).resolve_left h
  grind

theorem nonconstant (hi : ∀ i j, x i = x j → i = j)
    (hj : ∀ i j, y i = y j → i = j)
    {r s w : F} (h : ∀ i, (r-x i)*(y i-s) = w) : w ≠ 0 := by
  intro hw
  have h₀ (i : Seven) : x i = r ∨ y i = s := by
    rcases Field.of_mul_eq_zero ((h i).trans hw) with h'|h'
    · exact Or.inl (by grind)
    · exact Or.inr (by grind)
  have f {i j : Seven} (hn : i ≠ j) (he : x i = r) (hf : x j = r) : False :=
    hn (hi i j (he.trans hf.symm))
  have g {i j : Seven} (hn : i ≠ j) (he : y i = s) (hf : y j = s) : False :=
    hn (hj i j (he.trans hf.symm))
  rcases h₀ 0 with ha|ha <;> rcases h₀ 1 with hb|hb <;> rcases h₀ 2 with hc|hc
  · exact f (by decide) ha hb
  · exact f (by decide) ha hb
  · exact f (by decide) ha hc
  · exact g (by decide) hb hc
  · exact f (by decide) hb hc
  · exact g (by decide) ha hc
  · exact g (by decide) ha hb
  · exact g (by decide) ha hb

theorem normal (hi : ∀ i j, x i = x j → i = j)
    (hj : ∀ i j, y i = y j → i = j)
    (h : ∀ i, pair x 0 1 2 i*pair y 0 2 1 i = pair x 0 2 1 i*pair y 0 1 2 i) :
    (∃ m n, ∀ i, y i = m*x i+n) ∨ (∃ r s w, w ≠ 0 ∧ ∀ i, (r-x i)*(y i-s) = w) := by
  let A := (x 0-x 1)*(y 0-y 2)
  let B := (x 0-x 2)*(y 0-y 1)
  let C := A*x 2-B*x 1
  let D := A*x 2*y 1-B*x 1*y 2
  let E := B*y 2-A*y 1
  have eqn (i : Seven) : (C+(B-A)*x i)*y i = D+E*x i := by
    have H := h i
    unfold pair at H
    unfold C D E A B
    clear h hi hj
    grind
  by_cases he : B-A = 0
  · have hh : A ≠ 0 := nz (distinct hi (by decide : (0:Seven) ≠ 1))
        (distinct hj (by decide : (0:Seven) ≠ 2))
    have hc : C ≠ 0 := by
      have hb : B = A := by grind
      have ht : C = A*(x 2-x 1) := by unfold C; rw [hb]; grind
      rw [ht]
      exact nz hh (distinct hi (by decide))
    obtain ⟨m,hm⟩ := solve C E hc
    obtain ⟨n,hn⟩ := solve C D hc
    refine Or.inl ⟨m,n,fun i => cancel hc ?_⟩
    have H := eqn i
    rw [he] at H
    grind
  obtain ⟨r,hr⟩ := solve (B-A) (-C) he
  obtain ⟨s,hs⟩ := solve (B-A) E he
  obtain ⟨w,hw⟩ := solve (B-A) (-(D+E*r)) he
  have hw' (i : Seven) : (r-x i)*(y i-s) = w := by
    apply cancel he
    have H := eqn i
    calc
      _ = (B-A)*r*y i - (B-A)*s*(r-x i) - ((C+(B-A)*x i)*y i) + C*y i := by
        clear H he hr hs hw
        grind
      _ = _ := by rw [H,hr,hs,hw]; grind
  exact Or.inr ⟨r,s,w,nonconstant hi hj hw',hw'⟩

end Septic.SurfaceCubics

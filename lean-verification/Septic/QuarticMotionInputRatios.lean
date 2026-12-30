import Septic.QuarticMotionRationalMap
import Septic.QuarticMotionMarkedField

/-! Записка 62. §8. Рациональная карта направлений при раздувании точки входа. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}
open Polynomial Motions
variable {b' : Fin 3 → Resid V} {A B Z' : M} {D : Derivation k M M}
    {ρ : constants D →+* Resid V}
open IntermediateField
variable {F : IntermediateField k M} {σ : F →+* Resid V}
variable {l : Label} [Algebra k (Resid V)]

def increment (X : Label → M) (t : Label → k) (i : Label) := X i - algebraMap k M (t i)

def twoRatios (x : Label → M) (i j l : Label) := ![x j / x i,x l / x i]

noncomputable abbrev chartField (X : Label → M) (t : Label → k) (i j l : Label) :=
  adjoin k (Set.range (twoRatios (increment X t) i j l))

theorem chart_inside (X : Label → M) (t : Label → k) (i j l : Label) :
    chartField X t i j l ≤ labelField k X := by
  let L := labelField k X
  have he (m : Label) : increment X t m ∈ L :=
    sub_mem (subset_adjoin k _ (Set.mem_range_self m)) (L.algebraMap_mem _)
  apply adjoin_le_iff.mpr
  rintro _ ⟨m,rfl⟩
  fin_cases m
  · exact div_mem (he j) (he i)
  exact div_mem (he l) (he i)

theorem chart_generates (X : Label → M) (t : Label → k) (i j l : Label) :
    (adjoin (chartField X t i j l) (Set.range X)).restrictScalars k = labelField k X := by
  rw [restrictScalars_adjoin_eq_sup]
  exact sup_eq_right.mpr (chart_inside X t i j l)

theorem ratio_specialization (hr : OverBase V (algebraMap k (Resid V)))
    (hx : ∀ i, Jet (algebraMap k (Resid V)) c (X i) (t i) (d i))
    (hi : d i ≠ 0) (hh : AlgebraicIndependent k (twoRatios d i j l)) :
    increment X t i ≠ 0 ∧
    ∃ σ : chartField X t i j l →ₐ[k] Resid V,
      (∀ a : chartField X t i j l, Reduces V (a : M) (σ a)) ∧
      Set.range σ = (adjoin k (Set.range (twoRatios d i j l)) : Set (Resid V)) := by
  have hn := mul_ne_zero_iff.mp ((hx i).slope.ne_zero hi)
  have he (m : Label) : Reduces V (increment X t m / increment X t i) (d m / d i) := by
    have hu := (hx m).slope.div (hx i).slope hi
    rw [mul_div_mul_left _ _ hn.1] at hu
    exact hu
  refine ⟨hn.2,rational_map hr ?_ hh⟩
  intro m
  fin_cases m
  · exact he j
  exact he l

end Septic.QuarticMotion

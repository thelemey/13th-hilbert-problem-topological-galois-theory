import Septic.BranchSupport
import Septic.OddFibers

/-! Записка 51. Двойное отношение четырёх прообразов восстанавливает s с конечной неоднозначностью. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}

theorem pre_difference {a b : F} (ha : pre B t = some a) (hb : pre B u = some b) :
    a-b = (t-u)*(B.a*B.e-B.b*B.c)/(slope B t*slope B u) := by
  obtain ⟨ht,he⟩ := root_finite a ha
  obtain ⟨hu,hf⟩ := root_finite b hb
  rw [eq_div_iff (mul_ne_zero ht hu),← pre_det]
  linear_combination slope B u*he - slope B t*hf

theorem RegularFour.cross {a b c e : F} (h : RegularFour s)
    (ha : pre B 1 = some a) (hb : pre B (-1) = some b)
    (hc : pre B s = some c) (he : pre B (-s) = some e) :
    (a-c)*(b-e)/((a-e)*(b-c)) = ((1-s)/(1+s))^2 := by
  have hn := B.det
  have h₁ := (root_finite a ha).1
  have h₂ := (root_finite b hb).1
  have h₃ := (root_finite c hc).1
  have h₄ := (root_finite e he).1
  have hs : 1+s ≠ 0 := fun h' => h.neg (by linear_combination h')
  rw [pre_difference ha hc,pre_difference hb he,pre_difference ha he,pre_difference hb hc,
      show (1:F)- -s = 1+s by ring,show (-1:F)-s = -(1+s) by ring]
  field_simp
  ring

theorem RegularFour.varies [CharZero F] (h : RegularFour s) (ht : Transcendental k s)
    (B : Frame F) : Varies k (supportFour B s) := by
  intro hh
  obtain ⟨a,ha,ha'⟩ := hh (pre B 1) (by simp [supportFour])
  obtain ⟨b,hb,hb'⟩ := hh (pre B (-1)) (by simp [supportFour])
  obtain ⟨c,hc,hc'⟩ := hh (pre B s) (by simp [supportFour])
  obtain ⟨e,he,he'⟩ := hh (pre B (-s)) (by simp [supportFour])
  let D := algebraicClosure k F
  have hd {x y : F} (hx : IsAlgebraic k x) (hy : IsAlgebraic k y) :
      IsAlgebraic k (x/y) := mem_algebraicClosure_iff.mp
    (D.div_mem (mem_algebraicClosure_iff.mpr hx) (mem_algebraicClosure_iff.mpr hy))
  let r := (1-s)/(1+s)
  have hr : IsAlgebraic k r := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    unfold r
    rw [← h.cross ha hb hc he]
    exact hd ((ha'.sub hc').mul (hb'.sub he')) ((ha'.sub he').mul (hb'.sub hc'))
  have hs : 1+s ≠ 0 := fun h' => h.neg (by linear_combination h')
  have hn : 1+r ≠ 0 := by
    unfold r
    field_simp
    norm_num [hs]
  have hu : s = (1-r)/(1+r) := by
    rw [eq_div_iff hn]
    unfold r
    field_simp
    ring
  exact ht (hu.symm ▸ hd (isAlgebraic_one.sub hr) (isAlgebraic_one.add hr))

end Septic.Parameters

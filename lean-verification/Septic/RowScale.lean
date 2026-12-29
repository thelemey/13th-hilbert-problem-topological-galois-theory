import Septic.CoordinateField

/-! Записка 50. Отношение двух ненулевых коэффициентов измеряет относительный масштаб строк. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

noncomputable def leadEntry (a b : M) := if a = 0 then b else a

noncomputable def rowRatio (B : Frame M) := leadEntry B.a B.b / leadEntry B.c B.e

theorem row_ne {a b : M} (h : ¬(a = 0 ∧ b = 0)) : leadEntry a b ≠ 0 := by
  by_cases ha : a = 0 <;> simp_all [leadEntry]

theorem ratio_nonzero (B : Frame M) : rowRatio B ≠ 0 :=
  div_ne_zero (row_ne (by rintro ⟨ha,hb⟩;exact B.det (by simp [ha,hb])))
    (row_ne (by rintro ⟨ha,hb⟩;exact B.det (by simp [ha,hb])))

theorem row_mem (K : IntermediateField k M) (B : Frame M) :
    rowRatio B ∈ coordinates K (entries B) := by
  unfold rowRatio leadEntry
  split_ifs
  · exact ratio_mem K (entries B) 1 3
  · exact ratio_mem K (entries B) 1 2
  · exact ratio_mem K (entries B) 0 3
  · exact ratio_mem K (entries B) 0 2

def RowScales (G B : Frame M) (p q : M) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ G.a = p*B.a ∧ G.b = p*B.b ∧ G.c = q*B.c ∧ G.e = q*B.e

theorem RowScales.ratio (h : RowScales G B p q) : rowRatio G = p/q * rowRatio B := by
  obtain ⟨hp,hq,ha,hb,hc,he⟩ := h
  have hh (l x z : M) (hl : l ≠ 0) : leadEntry (l*x) (l*z) = l*leadEntry x z := by
    by_cases hx : x = 0 <;> simp [leadEntry,hx,hl]
  rw [rowRatio,ha,hb,hc,he,hh _ _ _ hp,hh _ _ _ hq,rowRatio,div_mul_div_comm]

theorem RowScales.graph (h : RowScales G B p q) (hb : GraphEq x y B.a B.b B.c B.e)
    (hg : GraphEq x z G.a G.b G.c G.e) (i : Label) : z i = p/q*y i := by
  obtain ⟨_,hq,ha,hb',hc,he⟩ := h
  have hh := hg i
  rw [ha,hb',hc,he] at hh
  rw [div_mul_eq_mul_div,eq_div_iff hq]
  apply mul_left_cancel₀ (hb.finite B.det i)
  linear_combination hh - p*hb i

end Septic.Descent

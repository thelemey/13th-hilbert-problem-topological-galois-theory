import Septic.HasseChangeBasis

/-! Записка 04. §7, лемма 4. Переход от аффинного сечения конуса к нормированному проективному сечению. -/
namespace Septic.CurveIndex
open Finset IntermediateField
open scoped Classical
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] {d : ℕ}
    {A : Fin (d+1) × Option I → M} {x : I → M}

def normalEntry (A : Fin (d+1) × Option I → M) (j : I) := -A (0,some j) / A (0,none)

def normalRows (A : Fin (d+1) × Option I → M) (p : Fin (d+1) × I) :=
  if p.1 = 0 then normalEntry A p.2 else A (p.1,some p.2) + A (p.1,none)*normalEntry A p.2

def normalData (A : Fin (d+1) × Option I → M) : Fin (d+1) × Option I → M
  | (i,none) => A (i,none)
  | (i,some j) => normalRows A (i,j)

theorem normal_rows_independent (hi : AlgebraicIndependent k A) :
    AlgebraicIndependent k (normalRows A) := by
  let D := adjoin k (Set.range (normalData A))
  have hm (p) : normalData A p ∈ D := subset_adjoin _ _ (Set.mem_range_self p)
  have hc (i) : A (i,none) ∈ D := hm (i,none)
  have h₀ (j) : normalEntry A j ∈ D := by
    have hh : normalRows A (0,j) ∈ D := hm (0,some j)
    simpa only [normalRows,if_true] using hh
  have ha : AlgebraicIndependent k (normalData A) := by
    apply HasseWitt.independent_generators hi
    rintro ⟨i,_|j⟩
    · exact hc i
    by_cases h : i = 0
    · subst i
      have hh := D.neg_mem (D.mul_mem (h₀ j) (hc 0))
      rwa [normalEntry,div_mul_cancel₀ _ (hi.ne_zero _),neg_neg] at hh
    have hh : normalRows A (i,j) ∈ D := hm (i,some j)
    rw [normalRows,if_neg h] at hh
    exact (add_sub_cancel_right _ _ : A (i,some j) + A (i,none)*normalEntry A j -
      A (i,none)*normalEntry A j = A (i,some j)) ▸ D.sub_mem hh (D.mul_mem (hc i) (h₀ j))
  apply ha.comp (fun p : Fin (d+1) × I => (p.1,some p.2))
  rintro ⟨i,j⟩ ⟨l,m⟩
  simp

end Septic.CurveIndex

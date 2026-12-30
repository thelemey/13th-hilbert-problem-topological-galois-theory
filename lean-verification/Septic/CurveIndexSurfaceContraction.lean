import Septic.CostConeBase

/-! Записка 04. §7. Полнота соотношений при независимых оставшихся коэффициентах. -/
namespace Septic.CurveIndex
open Finset MvPolynomial Cost
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ} {I : Ideal (RootRing k n)}
variable {P : Ideal (RootRing k (m+r))}

theorem cone_relations (hc : (coneIdeal k m r).IsPrime)
    (hp : coneIdeal k m r ≤ P) (hi : Function.Injective (tailMap P)) :
    P = coneIdeal k m r := by
  letI := vieta_finite k (m+r)
  have hl : P.under (SymRing k (m+r)) ≤ (coneIdeal k m r).under (SymRing k (m+r)) := by
    intro a ha
    have hh : coefficientCut k m r a = 0 := by
      apply hi
      rw [tail_covers hp,map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have hu := tail_covers (P:=coneIdeal k m r) le_rfl a
    rw [hh,map_zero] at hu
    change a.val ∈ coneIdeal k m r
    exact Ideal.Quotient.eq_zero_iff_mem.mp hu.symm
  apply le_antisymm _ hp
  intro b hb
  by_contra hn
  exact (Ideal.comap_lt_comap_of_integral_mem_sdiff hp ⟨hb,hn⟩
    (Algebra.IsIntegral.isIntegral (R:=SymRing k (m+r)) b)).not_ge hl

end Septic.CurveIndex

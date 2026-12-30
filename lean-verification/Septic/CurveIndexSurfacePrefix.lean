import Septic.CostConeBase

/-! Записка 04. §7. Переход между соседними полными пересечениями. -/
namespace Septic.CurveIndex
open Finset MvPolynomial Cost
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ} {I : Ideal (RootRing k n)}

def prefixIdeal (k : Type) [Field k] (n m : ℕ) : Ideal (RootRing k n) :=
  Ideal.span (Set.range fun i : Fin m => esymm (Fin n) k (i.val+1))

theorem prefix_le : prefixIdeal k n m ≤ I ↔
    ∀ d : ℕ, 0 < d → d ≤ m → esymm (Fin n) k d ∈ I := by
  rw [prefixIdeal,Ideal.span_le]
  constructor
  · intro h d hd hm
    obtain _|d := d
    · contradiction
    exact h (Set.mem_range_self (⟨d,by omega⟩ : Fin m))
  rintro h _ ⟨i,rfl⟩
  exact h _ (Nat.succ_pos _) i.isLt

theorem prefix_next (k : Type) [Field k] (n m : ℕ) :
    prefixIdeal k n (m+1) = prefixIdeal k n m ⊔ Ideal.span {esymm (Fin n) k (m+1)} := by
  apply le_antisymm
  · apply prefix_le.mpr
    intro d hd hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hl
    · exact (le_sup_right : Ideal.span {esymm (Fin n) k _} ≤
        prefixIdeal k n m ⊔ _) (Ideal.subset_span (by simp))
    exact (le_sup_left : prefixIdeal k n m ≤ _)
      (prefix_le.mp le_rfl _ hd (by omega))
  apply sup_le
  · exact prefix_le.mpr fun d hd hm => prefix_le.mp le_rfl d hd (by omega)
  rw [Ideal.span_le,Set.singleton_subset_iff]
  exact prefix_le.mp le_rfl _ (Nat.succ_pos _) le_rfl

theorem tail_avoids (hr : 0 < r) {P : Ideal (RootRing k (m+r))}
    (hp : P ∈ (coneIdeal k m r).minimalPrimes) :
    esymm (Fin (m+r)) k (m+1) ∉ P := by
  intro hh
  let i : Fin r := ⟨0,hr⟩
  apply (X_ne_zero (R:=k) i)
  apply tail_injective hp
  rw [map_zero,tailMap,aeval_X]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hh

end Septic.CurveIndex

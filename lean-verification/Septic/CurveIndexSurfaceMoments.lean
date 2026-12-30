import Septic.CurveIndexSurfacePrefix
import Septic.CurveIndexOrbitNewton

/-! Записка 04. §7. Тождества Ньютона на каждом начальном отрезке степеней в семи координатах. -/
namespace Septic.CurveIndex
open Finset MvPolynomial Cost
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ} {I : Ideal (RootRing k n)}

variable [CharZero k] {J : Ideal (RootRing k 7)} {d : ℕ}

theorem prefix_newton (hm : m ≤ 5)
    (h : (∀ i, 0 < i → i ≤ m → esymm (Fin 7) k i ∈ J) ∨
      (∀ i, 0 < i → i ≤ m → psum (Fin 7) k i ∈ J))
    (hd : 0 < d) (hu : d ≤ m) :
    esymm (Fin 7) k d ∈ J ∧ psum (Fin 7) k d ∈ J := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have he := chosen_step (I:=J) (j:=1) (.inl rfl) (d:=d) (by unfold chosen;omega)
      (fun i hl hi => ih i hl hi.1 (by omega))
    rcases h with ha|ha
    · exact ⟨ha d hd hu,he.mpr (ha d hd hu)⟩
    exact ⟨he.mp (ha d hd hu),ha d hd hu⟩

def prefixSums (k : Type) [Field k] (m : ℕ) : Ideal (RootRing k 7) :=
  Ideal.span (psum (Fin 7) k '' {d | 0 < d ∧ d ≤ m})

omit [CharZero k] in
theorem prefix_sums_le : prefixSums k m ≤ J ↔
    ∀ i, 0 < i → i ≤ m → psum (Fin 7) k i ∈ J := by
  rw [prefixSums,Ideal.span_le]
  exact ⟨fun h i hi hu => h ⟨i,⟨hi,hu⟩,rfl⟩,by rintro h _ ⟨i,⟨hi,hu⟩,rfl⟩;exact h i hi hu⟩

theorem prefix_sums_eq (k : Type) [Field k] [CharZero k] (hm : m ≤ 5) :
    prefixSums k m = prefixIdeal k 7 m := by
  apply le_antisymm
  · exact prefix_sums_le.mpr fun _ hd hu =>
      (prefix_newton hm (.inl (prefix_le.mp le_rfl)) hd hu).2
  exact prefix_le.mpr fun _ hd hu =>
    (prefix_newton hm (.inr (prefix_sums_le.mp le_rfl)) hd hu).1

end Septic.CurveIndex

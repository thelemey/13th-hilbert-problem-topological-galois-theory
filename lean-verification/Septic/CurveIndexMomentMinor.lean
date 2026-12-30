import Septic.CurveIndexManyValues
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.EquivFin

/-! Записка 04. §7 и записка 02, §2. Ненулевой якобиан в проективной карте вне всех нулевых координат. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {m n : ℕ} {x : Fin n → k}

theorem pivots [CharZero k] (hx : ∀ j : Fin m, ∑ i, x i ^ (j.val+1) = 0)
    (hn : ∃ i, x i ≠ 0) (r : Fin n) :
    ∃ p : Fin m ↪ Fin n, Function.Injective (x ∘ p) ∧ ∀ j, p j ≠ r ∧ x (p j) ≠ 0 := by
  let T := (nonzeroValues x).erase (x r)
  have hc : m ≤ T.card := by
    have hh := many_values hx hn
    by_cases hr : x r ∈ nonzeroValues x
    · have he : T.card + 1 = (nonzeroValues x).card := card_erase_add_one hr
      omega
    rw [show T = nonzeroValues x from erase_eq_of_notMem hr]
    exact hh.le
  obtain ⟨e⟩ : Nonempty (Fin m ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  have he (j) := mem_nonzero_values.mp (mem_erase.mp (e j).property).2
  choose p hp using fun j => (he j).2
  have hi {i j} (h : x (p i) = x (p j)) : i = j :=
    e.injective (Subtype.ext ((hp i).symm.trans (h.trans (hp j))))
  refine ⟨⟨p,fun _ _ h => hi (congrArg x h)⟩,fun _ _ h => hi h,fun j => ?_⟩
  change p j ≠ r ∧ x (p j) ≠ 0
  rw [hp]
  exact ⟨fun h => (mem_erase.mp (e j).property).1 ((hp j).symm.trans (congrArg x h)),(he j).1⟩

noncomputable def momentMinor (x : Fin n → k) (p : Fin m ↪ Fin n) :=
  Matrix.of (fun i j : Fin m => ((j.val:k) + 1) * x (p i)^j.val)

theorem moment_minor_ne [CharZero k] {p : Fin m ↪ Fin n} (hi : Function.Injective (x ∘ p)) :
    (momentMinor x p).det ≠ 0 := by
  have hh : momentMinor x p = Matrix.of (fun i j : Fin m =>
      ((j.val:k) + 1) * Matrix.vandermonde (x ∘ p) i j) := rfl
  rw [hh,Matrix.det_mul_row (fun j : Fin m => (j.val:k) + 1)]
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => ?_)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hi)
  exact_mod_cast Nat.succ_ne_zero j.val

end Septic.CurveIndex

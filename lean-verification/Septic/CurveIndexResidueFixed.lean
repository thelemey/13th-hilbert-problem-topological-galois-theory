import Septic.CurveIndexResidueNonzero
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Записка 04. §2, лемма 3. На инерции вычет коцепи принадлежит полю констант. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G E F : Type} [Field k] [Group G] [Field E] [Field F] [Algebra k E] [Algebra k F]
    {σ : G →* (E ≃ₐ[k] E)} {u : G → E} {c : G → G → kˣ}
    {x y : G} {r : E} {a : F} {β : F ≃ₐ[k] F} {n : ℕ}
variable {p : ScalarPlace k E F}

theorem power_constant [IsAlgClosed k] (hn : 0 < n) {t : k}
    (he : a ^ n = algebraMap k F t) : ∃ b : k, algebraMap k F b = a := by
  have hh : IsAlgebraic k (a^n) := he.symm ▸ isAlgebraic_algebraMap t
  have hi := IsAlgebraic.of_pow hn hh
  let L := IntermediateField.adjoin k ({a} : Set F)
  letI : Algebra.IsAlgebraic k L := IntermediateField.isAlgebraic_adjoin_simple hi.isIntegral
  have hl : a ∈ L := IntermediateField.mem_adjoin_simple_self k a
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L] at hl
  exact hl

theorem ScalarPlace.inertia [IsAlgClosed k] (h : p.over (σ x) 1) (hr : p.atValue r a)
    (hn : 0 < n) {t : kˣ} (he : ∏ i ∈ range n, σ (x^i) r = algebraMap k E (t : k)) :
    ∃ b : k, algebraMap k F b = a := by
  have hh := p.cycle h hr n
  rw [he] at hh
  exact power_constant (t:=(t : k)) hn (by simpa using p.uniq hh (p.const (t : k)))

end Septic.CurveIndex

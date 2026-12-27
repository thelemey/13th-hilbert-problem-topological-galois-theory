import Septic.PencilResultant
import Septic.DiagramEighth
import Septic.DiagramSystem
import Septic.SepticVelocity

/-! Записка 47. Семь заданных пар определяют все коэффициенты
результанта по двум старшим. Остаётся линейный множитель. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M} {U W : Form M} {z : Row M}
open Polynomial

theorem eliminant_zero {u v : M} (h : atPair U u v = 0) (g : atPair W u v = 0) :
    (eliminant U W).eval u = 0 := by
  obtain ⟨h₁,h₂⟩ := common_quad (specialize U u) (specialize W u) h g
  rw [eliminant_eval]
  rw [← h₁,← h₂]
  ring

theorem eliminant_factor (hx : RootLabels a b c x) (h : Fits x T 1 0 U) (g : Fits x T 0 1 W) :
    eliminant U W = (C (baseResultant U W)*X + C (nextResultant U W)) * septic a b c := by
  let L := C (baseResultant U W)*X + C (nextResultant U W)
  have hl : LeadingTwo L 0 (baseResultant U W) (nextResultant U W) := by
    constructor
    · unfold L;compute_degree!
    · simp [L]
    · simp [L]
  have hs : LeadingTwo (septic a b c) 6 1 0 := by
    refine ⟨(degree_septic a b c).le,?_,?_⟩ <;> simp [septic,coeff_X_pow,coeff_C_mul,coeff_one]
  have hh : LeadingTwo (eliminant U W - L * septic a b c) 7 0 0 := by
    simpa using (eliminant_top U W).sub (hl.mul hs)
  apply sub_eq_zero.mp
  apply vanishes_at_seven hx.inj
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rcases (show n = 7 ∨ n = 8 ∨ 8 < n by omega) with rfl|rfl|hu
    · exact hh.next
    · exact hh.top
    · exact coeff_eq_zero_of_natDegree_lt (hh.bound.trans_lt hu)
  · intro i
    rw [map_sub,map_mul,eval_septic,hx.roots,mul_zero,sub_zero]
    simpa only [aeval_def,Algebra.algebraMap_self,eval₂_id] using
      eliminant_zero (h.points i) (g.points i)

end Septic.Diagram

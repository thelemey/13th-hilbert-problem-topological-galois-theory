import Septic.CurveIndexHurwitzDouble

/-! Записка 04. §5. Одновременная нормальная форма двойной транспозиции и двух трёхциклов. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {a b c g : Perm Label} {i j u v : Label}
open Threshold.Fano

def bridge (d : Label) := swap 0 6 * swap d 3

theorem double_normal (ha : TwoEdges a) (h : Crosses a doubleThree) :
    ∃ (p : Perm Label) (d : Label), (d = 1 ∨ d = 2) ∧ p*a*p⁻¹ = bridge d ∧
      p*doubleThree*p⁻¹ = doubleThree := by
  obtain ⟨d,hd,l,hl,he⟩ := extra_edge ha h
  obtain ⟨p,hp,hc⟩ := cycle_reorder (h.moved (show doubleThree 6 = 6 from rfl)) hl
  refine ⟨p⁻¹,d,hd,?_,?_⟩
  · have hh : TwoEdges (p⁻¹*a*p) := by simpa using ha.transport p⁻¹
    have hu : (p⁻¹*a*p) 0 = 6 := by
      apply p.injective
      rw [mul_apply,mul_apply,apply_inv_self,hp,hp]
      exact ha.flip 6
    have hv : (p⁻¹*a*p) d = 3 := by
      apply p.injective
      rw [mul_apply,mul_apply,apply_inv_self,hp,hp]
      exact he
    rw [inv_inv]
    exact hh.pair hu hv (by decide) (by rcases hd with rfl|rfl <;> decide) (by rcases hd with rfl|rfl <;> decide) (by rcases hd with rfl|rfl <;> decide)
  rw [inv_inv,mul_assoc,← hc.eq,inv_mul_cancel_left]

theorem hurwitz_normal (ha : TwoEdges a) (hb : b.cycleType = {3,3}) (h : Crosses a b) :
    ∃ (p : Perm Label) (d : Label), (d = 1 ∨ d = 2) ∧ p*a*p⁻¹ = bridge d ∧
      p*b*p⁻¹ = doubleThree := by
  obtain ⟨g,he⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr (hb.trans double_type.symm))
  have ht := h.transport g
  rw [he] at ht
  obtain ⟨p,d,hd,h₁,h₂⟩ := double_normal (ha.transport g) ht
  refine ⟨p*g,d,hd,?_,?_⟩
  · simpa only [mul_inv_rev,mul_assoc] using h₁
  rw [← he] at h₂ ⊢
  simpa only [mul_inv_rev,mul_assoc] using h₂

end Septic.CurveIndex

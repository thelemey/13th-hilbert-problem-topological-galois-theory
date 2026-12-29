import Septic.DegreeZero

/-! Записка 51. Чётность порядков равносильна существованию единственного полудивизора степени нуль. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰}
    {a b : Option F} {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation F M M}

open Pic

def Half (x : M) (Z : Div0 F M) : Prop :=
  ∀ v, CurvePlace F v → 2 * Z.val v = placeOrder v x

theorem Half.unique {Z U : Div0 F M} (h : Half x Z) (g : Half x U) : Z = U := by
  apply Subtype.ext
  funext v
  by_cases hv : CurvePlace F v
  · exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ((h v hv).trans (g v hv).symm)
  exact (not_ne_iff.mp (mt (valid Z) hv)).trans (not_ne_iff.mp (mt (valid U) hv)).symm

theorem half_iff [CharZero M] [IsAlgClosed F] (h : CurveField F M) (x : M) :
    (∀ v, CurvePlace F v → 2 ∣ placeOrder v x) ↔ ∃! Z : Div0 F M, Half x Z := by
  constructor
  · intro he
    obtain ⟨S,hs,hc⟩ := h.support {x}
    have hu := hc x (mem_singleton_self x)
    let f (v : Valuation M ℤᵐ⁰) := if CurvePlace F v then placeOrder v x / 2 else 0
    have hh (v) (hv : CurvePlace F v) : 2 * f v = placeOrder v x := by
      unfold f
      rw [if_pos hv]
      have ht := he v hv
      omega
    have hf : f ∈ zeroCycles F M := by
      refine ⟨S,⟨hs,fun v hv => ?_⟩,?_⟩
      · by_cases hw : CurvePlace F v
        · apply hu v hw
          intro hz
          exact hv (by simp [f,hz])
        exact (hv (if_neg hw)).elim
      have ht : 2 * ∑ v ∈ S, f v = 0 := by
        rw [mul_sum,sum_congr rfl fun v hv => hh v (hs v hv),h.sum hs hu]
      omega
    have hz : Half x (⟨f,hf⟩ : Div0 F M) := hh
    exact ⟨_,hz,fun _ hz' => Half.unique hz' hz⟩
  rintro ⟨Z,hz,_⟩ v hv
  exact ⟨_,(hz v hv).symm⟩

end Septic.Parameters

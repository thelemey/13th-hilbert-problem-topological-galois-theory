import Septic.CurveIndexSquareSums
import Septic.CurveIndexSectionArray

/-! Записка 04. §6. Два семейства сечений квадрата расслоения. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    {c : Array3 D}
open Threshold.Fano

theorem twice_preserved (hf : Preserved τ f) : Preserved τ (timesDiv 2 f) := by
  intro g w
  rw [timesDiv,timesDiv,hf g w]

theorem SectionArray.star (hc : SectionArray τ f c) (i : Label) :
    starSum c i ∈ divisorSpace k (timesDiv 2 f) := by
  apply Submodule.sum_mem
  intro j _
  exact Submodule.sum_mem _ (fun l _ => series_pow (hc.section_mem _ _ _) _)

theorem SectionArray.plane (hc : SectionArray τ f c) (x : Planes) :
    planeSum c x ∈ divisorSpace k (timesDiv 2 f) := by
  apply Submodule.sum_mem
  intro i _
  exact Submodule.sum_mem _ (fun j _ => series_pow (hc.section_mem _ _ _) _)

theorem SectionArray.star_action (hc : SectionArray τ f c) (g : A7) (i : Label) :
    τ g (starSum c i) = starSum c (g • i) := by
  refine Eq.trans ?_ (star_move c g.val i)
  simp only [starSum,map_sum,map_pow,hc.equivariant,relabel]

theorem SectionArray.plane_action (hc : SectionArray τ f c) (g : A7) (x : Planes) :
    τ g (planeSum c x) = planeSum c (g.val • x) := by
  refine Eq.trans ?_ (plane_move c g.val x)
  simp only [planeSum,map_sum,map_pow,hc.equivariant,relabel]

end Septic.CurveIndex

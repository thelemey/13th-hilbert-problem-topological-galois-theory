import Septic.ScaleValues
import Septic.SingularSlopes
import Septic.VeroneseSix

/-! Записка 50. Лемма 2. Совпадение образов Веронезе на шести или семи метках. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {z w : Label → M} {L R : Fin 3 → Vec M} {B C : Presentation M}

def net (L R : Fin 3 → Vec M) (v : Vec M) (a : M) : Form M :=
  ![Prod.fst ∘ L,Prod.snd ∘ L,fun j => a*area v (R j)]

theorem net_det (L R : Fin 3 → Vec M) (v : Vec M) (a : M) :
    determinant (net L R v a) = a * area v (meet L R) := by
  simp [net,determinant,normal,meet,area]
  ring

theorem net_third (L R : Fin 3 → Vec M) (v : Vec M) (a x : M) :
    quad (net L R v a 2) x = a*area v (vector R x) := by
  simp [net,quad,area,vector]
  ring

theorem matched_net (h₁ : Values B.l t z) (h₂ : Values B.r u z)
    (h₃ : Values C.l t w) (h₄ : Values C.r u w) (hz : Function.Injective z)
    (hm : meet B.l C.l ≠ 0) (hn : meet C.l B.l ≠ 0)
    {a b : M} (ha₀ : a ≠ 0) (hb₀ : b ≠ 0)
    (ha : meet B.r C.r = a • meet B.l C.l)
    (hb : meet C.r B.r = b • meet C.l B.l) :
    ∃ s : Finset Label, 6 ≤ s.card ∧ Related t u s := by
  have hex : ∃ v, area v (meet B.l C.l) ≠ 0 := by
    by_contra! h
    exact hm (Prod.ext (by simpa [area] using h (0,1)) (by simpa [area] using h (1,0)))
  obtain ⟨v,hv⟩ := hex
  obtain ⟨s,hs,hq⟩ := few_exceptions hz hn
  refine ⟨s,hs,net B.l C.l v b,net B.r C.r v a,
    fun i => denominator B.l (t i)/denominator B.r (u i),?_,?_,?_⟩
  · rw [net_det]
    exact mul_ne_zero hb₀ hv
  · rw [net_det,ha,area_smul]
    exact mul_ne_zero ha₀ (mul_ne_zero ha₀ hv)
  intro i hi
  have hx : denominator B.l (t i) ≠ 0 := (h₁ i).1
  have hy : denominator B.r (u i) ≠ 0 := (h₂ i).1
  refine ⟨div_ne_zero hx hy,?_⟩
  intro j
  rw [div_mul_eq_mul_div,eq_div_iff hy]
  fin_cases j
  · change quad (Prod.fst ∘ B.l) (t i) * _ = _ * quad (Prod.fst ∘ B.r) (u i)
    rw [← (h₁ i).2,← (h₂ i).2]
    unfold denominator
    ring
  · rfl
  · change quad (net B.l C.l v b 2) (t i) * _ = _ * quad (net B.r C.r v a 2) (u i)
    rw [net_third,net_third,h₃.linear,h₄.linear]
    linear_combination -area v (w i,1) * same_scale h₁ h₂ h₃ h₄ ha hb i (hq i hi)

end Septic.Descent

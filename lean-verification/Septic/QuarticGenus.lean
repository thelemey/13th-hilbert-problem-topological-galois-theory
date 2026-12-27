import Septic.CubicProportional
import Septic.GeneratedCover

/-! Записка 47. Поле двойного накрытия прямой по бинарной
квартике с ненулевым дискриминантом имеет род один. -/
namespace Septic.Diagram
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {s a b c : F} {v : Valuation M ℤᵐ⁰}
variable {Q : Quartic F}

theorem mapped_cubic_factor (ht : Q 4 = 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : quarticAt Q a = 0) (hb : quarticAt Q b = 0) (hc : quarticAt Q c = 0) (x : M) :
    quarticAt (algebraMap F M ∘ Q) x =
      algebraMap F M (-(Q 3))*layerValue x a*layerValue x b*layerValue x c := by
  have he := cubic_coeffs ht hab hac hbc ha hb hc
  simp only [quarticAt,Function.comp_apply,he 0,he 1,he 2,ht]
  simp [monicCoeffs,layerValue]
  ring

theorem cubic_genus [CharZero M] [IsAlgClosed F] (ht : Q 4 = 0) (hd : jDen Q ≠ 0)
    (hx : Transcendental F x) (hg : PairGenerates F x y)
    (he : y^2 = quarticAt (algebraMap F M ∘ Q) x) :
    CurveField F M ∧ gapGenus F M = 1 := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := cubic_split_points ht hd
  have hh : CubicCover x y (-(Q 3)) a b c :=
    ⟨hx,neg_ne_zero.mpr (cubic_lead_ne ht hd),hab,hac,hbc,
      he.trans (mapped_cubic_factor ht hab hac hbc ha hb hc x)⟩
  exact hh.generated hg

theorem map_cubic_chart (Q : Quartic F) (s : F) :
    algebraMap F M ∘ cubicChart Q s = cubicChart (algebraMap F M ∘ Q) (algebraMap F M s) := by
  funext i
  fin_cases i <;> simp [cubicChart,flipQ,shiftQ,quarticAt,quarticD,map_ofNat]

theorem quartic_genus [CharZero M] [IsAlgClosed F] (hd : jDen Q ≠ 0)
    (hx : Transcendental F x) (hg : PairGenerates F x y)
    (he : y^2 = quarticAt (algebraMap F M ∘ Q) x) :
    CurveField F M ∧ gapGenus F M = 1 := by
  obtain ⟨r,hr⟩ := quartic_root hd
  let z := x - algebraMap F M r
  have hz : Transcendental F z := by
    intro ht
    have hh := ht.add (isAlgebraic_algebraMap r)
    unfold z at hh
    rw [sub_add_cancel] at hh
    exact hx hh
  have hn : z ≠ 0 := fun h => hz (by rw [h]; exact isAlgebraic_zero)
  have hy : (z⁻¹^2*y)^2 = quarticAt (algebraMap F M ∘ cubicChart Q r) z⁻¹ := by
    unfold z at hn ⊢
    rw [map_cubic_chart,cubic_value _ hn,mul_pow,he,← pow_mul]
  apply cubic_genus (cubic_top hr) (by rwa [cubic_den]) (inverse_transcendental hz) _ hy
  intro D h1 h2
  have h3 : z ∈ D := by simpa only [inv_inv] using D.inv_mem h1
  apply hg
  · have hh := D.add_mem h3 (D.algebraMap_mem r)
    simpa [z] using hh
  · have hh := D.div_mem h2 (D.mul_mem h1 h1)
    rwa [← sq,mul_div_cancel_left₀ _ (pow_ne_zero _ (inv_ne_zero hn))] at hh

end Septic.Diagram

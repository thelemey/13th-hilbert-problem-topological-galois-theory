import Septic.FiniteLayer

/-! Записка 45. На каждом конечном слое сумма порядков
дискриминанта не меньше степени отображения, умноженной на
суммарное ветвление в слое. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}
    {u : Fin n → M} {K : IntermediateField F M}
    {a : F} {b : Fin n → ℕ} {d : Derivation F M M}

open scoped Classical
variable [CharZero M] [IsAlgClosed F] (hp : SinglePole F v n x) (hn : 0 < n)
    (hv : CurvePlace F v) (h : CurveField F M)
include hp hn hv h

theorem SinglePole.layer_bound (hu : ∀ i, SinglePole F v (i.val+n*b i) (u i))
    (hd : d ≠ 0) (hs : FiniteLayer x a S)
    (he : ∑ w ∈ S, placeOrder w (algebraMap F M a - x) = (n:ℤ)) :
    (n:ℤ) * ∑ w ∈ S, ramificationTerm d x w ≤
      ∑ w ∈ S, placeOrder w (traceArray F⟮x⟯ u).det := by
  have hx := hp.transcendental hv hn
  have ha := hp.det_ne hv hn h hu
  have hi (w) (hw : w ∈ S) (i) : w (u i) ≤ 1 := by
    refine (hu i).2.2 w ((hs w).mp hw).1 ?_
    rintro rfl
    have hh := order_nonneg _ (hs.integral hw)
    rw [hp.2.1] at hh
    omega
  have hh (w) (hw : w ∈ S) := h.fiber_det (shift_transcendental hx a) hs hi
    (by rw [shift_parameter];exact ha) hw
  have hl := sum_le_sum hh
  rw [← mul_sum,he,shift_parameter] at hl
  rw [h.layer_total hx hd hs he,mul_comm]
  exact hl

theorem SinglePole.away_bound (hu : ∀ i, SinglePole F v (i.val+n*b i) (u i))
    (hd : d ≠ 0) (B : Finset (Valuation M ℤᵐ⁰)) (hb : ∀ w ∈ B, CurvePlace F w) :
    ∃ U : Finset (Valuation M ℤᵐ⁰), (∀ w ∈ U, CurvePlace F w) ∧ v ∉ U ∧ B ⊆ insert v U ∧
      (n:ℤ) * ∑ w ∈ U, ramificationTerm d x w ≤
        ∑ w ∈ U, placeOrder w (traceArray F⟮x⟯ u).det := by
  classical
  have hx := hp.transcendental hv hn
  choose T hT he using h.layer hx
  have ha (w) (hw : w ∈ B.erase v) : ∃ a : F, w ∈ T a := by
    obtain ⟨hw',hm⟩ := mem_erase.mp hw
    obtain ⟨a,hs⟩ := h.residue (hb w hm) (hp.2.2 w (hb w hm) hw')
    exact ⟨a,(hT a w).mpr ⟨hb w hm,by rw [w.map_sub_swap]; exact hs⟩⟩
  choose! c hc using ha
  let A := (B.erase v).image c
  have hj : Set.PairwiseDisjoint (A : Set F) T := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun w hi hj => hij ((hT i).same (hT j) hi hj)
  refine ⟨A.biUnion T,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨a,_,hh⟩ := mem_biUnion.mp hw
    exact ((hT a w).mp hh).1
  · intro he'
    obtain ⟨a,_,hh⟩ := mem_biUnion.mp he'
    have hz := order_nonneg _ ((hT a).integral hh)
    rw [hp.2.1] at hz
    omega
  · intro w hw
    by_cases hw' : w = v
    · exact mem_insert.mpr (.inl hw')
    have hh := mem_erase.mpr ⟨hw',hw⟩
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨c w,mem_image_of_mem c hh,hc w hh⟩)
  · rw [sum_biUnion hj,sum_biUnion hj,mul_sum]
    exact sum_le_sum fun a _ => hp.layer_bound hn hv h hu hd (hT a)
      ((he a).trans (by rw [hp.degree hv hn h]))

end Septic

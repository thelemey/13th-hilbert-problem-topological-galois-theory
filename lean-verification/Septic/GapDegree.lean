import Septic.LayerBound

/-! Записка 45. Доказательство неравенства K ≤ 2g−2, где K —
степень канонического дивизора, а g — любая верхняя оценка
числа лакун в одной точке. Формула Римана–Роха не предполагается. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}
    {u : Fin n → M} {K : IntermediateField F M}
    {a : F} {b : Fin n → ℕ} {d : Derivation F M M}

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hv : CurvePlace F v)
    (hd : d ≠ 0)
include h hv hd

theorem SinglePole.degree_lower (hp : SinglePole F v n x) (hn : 0 < n)
    (hu : ∀ i, SinglePole F v (i.val+n*b i) (u i)) :
    (n:ℤ) * (canonicalDegree d + n + 1) ≤ -placeOrder v (traceArray F⟮x⟯ u).det := by
  classical
  let Δ := (traceArray F⟮x⟯ u).det
  have hx := hp.transcendental hv hn
  obtain ⟨S,hs,hc,he⟩ := h.ramification_support hd hx
  obtain ⟨T,ht,ht'⟩ := h.support {Δ}
  have hh (w) (hw : w ∈ S ∪ T) := (mem_union.mp hw).elim (hs w) (ht w)
  obtain ⟨U,hU,hv',hb,hl⟩ := hp.away_bound hn hv h hu hd (S ∪ T) hh
  have hw : ∀ w ∈ insert v U, CurvePlace F w := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact hv
    · exact hU w hw
  have hz : ∑ w ∈ insert v U, placeOrder w Δ = 0 :=
    h.sum hw fun w h₁ h₂ => hb (mem_union_right _ (ht' Δ (by simp) w h₁ h₂))
  rw [sum_insert hv'] at hz
  have hs' : ∑ w ∈ insert v U, ramificationTerm d x w =
      canonicalDegree d + 2 * (n:ℤ) := by
    rw [hp.degree hv hn h] at he
    rw [← he]
    exact (sum_subset (subset_union_left.trans hb) fun w hw' hn' =>
      not_ne_iff.mp (mt (hc w (hw w hw')) hn')).symm
  have ho : placeOrder v x < 0 := by rw [hp.2.1];omega
  rw [sum_insert hv',h.pole_term hv hd ho,poleOrder,hp.2.1,neg_neg,Int.toNat_natCast] at hs'
  have he' : ∑ w ∈ U, ramificationTerm d x w = canonicalDegree d + n + 1 := by omega
  rw [he'] at hl
  exact hl.trans (le_of_eq (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)))

theorem CurveField.canonical_le_of_gaps (hg : GapBound F v g) :
    canonicalDegree d ≤ 2*(g:ℤ)-2 := by
  obtain ⟨n,hn,x,hp⟩ := hg.some_pole
  obtain ⟨b,u,hu,hb⟩ := hg.table n
  have hl := (hp.degree_lower h hv hd hn hu).trans (hp.det_bound hv hn h hu hb)
  have he : (n:ℤ) * (canonicalDegree d + n + 1) ≤ n * ((n:ℤ)-1+2*g) := by
    convert hl using 1
    ring
  have hh := le_of_mul_le_mul_left he (by omega : 0 < (n:ℤ))
  omega

end Septic

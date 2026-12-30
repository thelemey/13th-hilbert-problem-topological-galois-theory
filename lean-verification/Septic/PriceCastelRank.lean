import Septic.PriceSectionRank
import Septic.PriceSectionIncrement
import Septic.PriceCastelSum

/-! Записка 58. §8. Верхняя оценка рода при отсутствии промежуточного поля в общем гиперплоском сечении. -/
namespace Septic.Price
open MvPolynomial Finset Module IntermediateField
open scoped Classical WithZero
variable {k M ι : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {x : ι → M} {p : MvPolynomial ι U} {m : MonomialOrder ι}
    {f : Valuation U ℤᵐ⁰ → ℤ} {r h : ℕ}

set_option maxHeartbeats 800000 in
theorem castel_rank [CharZero M] [IsAlgClosed k]
    [FiniteDimensional (adjoin k (Set.range x)) M]
    (hc : CurveField k U) (hd : Degree k f (finrank (adjoin k (Set.range x)) M))
    (hi : AlgebraicIndependent k x) (hp : m.leadingCoeff p = 1)
    (hq : ∀ q, aeval x q = 0 ↔ p ∣ q)
    (hs : ∀ w : Point k U, Size p w.val (WithZero.exp (f w.val)))
    (hn : NoMiddle (adjoin k (Set.range x)) M)
    (hr : 2 ≤ r) (ht : r+1 ≤ finrank k (divisorSpace k f)) :
    2 * gapGenus k U ≤ castelFormula (finrank (adjoin k (Set.range x)) M) r := by
  let P := adjoin k (Set.range x)
  let A := Submodule.span P (U.val '' (divisorSpace k f : Set U))
  have hl := section_rank hc hd hp (fun q => (hq q).mp) hs
  have he : r ≤ finrank P A :=
    Nat.le_of_succ_le_succ (ht.trans hl)
  have hb (t) : coeff t p ∈ divisorSpace k f := fun w => (hs w).1 t
  have ha : (1:M) ∈ A :=
    Submodule.subset_span ⟨_,hb (m.degree p),by rw [show coeff (m.degree p) p = 1 from hp,map_one]⟩
  have h₀ : p ≠ 0 := m.leadingCoeff_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  let d (i : ℕ) := finrank k (divisorSpace k (timesDiv i f))
  refine castel_sum d hr (degree_zero_series hc hd).2.ge ?_ (series_upper hc hd finrank_pos)
  intro i
  have hl' := series_growth hc hd hi h₀ ((hq p).mpr (dvd_refl _)) hb i
  exact (Nat.add_le_add (le_refl _) (power_growth hn ha hr he i)).trans hl'

end Septic.Price

import Septic.PriceRelations
import Septic.PriceSectionProducts

/-! Записка 58. §8. Нижняя оценка приращения размерности по рангу над полем сечения. -/
namespace Septic.Price
open MvPolynomial Finset Module IntermediateField
open scoped Classical WithZero
variable {k M ι : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {x : ι → M} {p : MvPolynomial ι U} {m : MonomialOrder ι}
    {f : Valuation U ℤᵐ⁰ → ℤ} {r h : ℕ}

theorem series_increment [FiniteDimensional (adjoin k (Set.range x)) M]
    {V W : Submodule k U} [FiniteDimensional k V] [FiniteDimensional k W]
    (hi : AlgebraicIndependent k x) (hp : p ≠ 0) (hz : aeval x p = 0)
    (hb : ∀ a ∈ W, ∀ t, a * coeff t p ∈ V) :
    finrank k W + finrank (adjoin k (Set.range x))
      (Submodule.span (adjoin k (Set.range x)) (U.val '' (V : Set U))) ≤ finrank k V := by
  let P := adjoin k (Set.range x)
  obtain ⟨s,hs,he,hu⟩ := exists_linearIndependent P (U.val '' (V : Set U))
  letI : Finite s := hu.finite
  letI := Fintype.ofFinite s
  choose u hv hx using fun i : s => hs i.property
  have hh : FreeAt k x (U.val ∘ u) := by
    rw [show (U.val ∘ u) = ((↑) : s → M) from funext hx]
    exact free_at hi hu
  have he' := finrank_span_eq_card hu
  rw [show Set.range ((↑) : s → M) = s from Subtype.range_coe,he] at he'
  rw [add_comm,he']
  exact increment_lower hh hv hp hz hb

theorem series_growth [CharZero M] [IsAlgClosed k]
    [FiniteDimensional (adjoin k (Set.range x)) M]
    (hc : CurveField k U) (hd : Degree k f h) (hi : AlgebraicIndependent k x)
    (hp : p ≠ 0) (hz : aeval x p = 0) (hb : ∀ t, coeff t p ∈ divisorSpace k f) (i : ℕ) :
    finrank k (divisorSpace k (timesDiv i f)) + finrank (adjoin k (Set.range x))
      ↥(Submodule.span (adjoin k (Set.range x)) (U.val '' (divisorSpace k f : Set U)) ^ (i+1)) ≤
      finrank k (divisorSpace k (timesDiv (i+1) f)) := by
  let P := adjoin k (Set.range x)
  obtain ⟨v,hv⟩ := hc.has_place
  have hfin (j : ℕ) : FiniteDimensional k (divisorSpace k (timesDiv j f)) :=
    (jump_dimension hc (hd.times j) (le_refl _) ⟨v,hv⟩).1
  letI := hfin i
  letI := hfin (i+1)
  have hl := (powers_over P (divisorSpace k f) (i+1)).trans
    (Submodule.span_mono (Set.image_mono (series_power f (i+1))))
  exact (Nat.add_le_add (le_refl _) (Submodule.finrank_mono hl)).trans
    (series_increment hi hp hz (fun _ ha t => series_mul ha (hb t)))

end Septic.Price

import Septic.PriceComplement
import Septic.PriceWidth
import Septic.PriceSections

/-! Записка 58. §2. Приращение размерности в точности равно степени композита. -/
namespace Septic.Price
open MvPolynomial Finset Module IntermediateField
open scoped Classical
variable {k M ι J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {U : IntermediateField k M} {x : ι → M}
variable {V W : Submodule k U} {p : MvPolynomial ι U} {u : J → U}
variable {m : MonomialOrder ι} {Γ B : Type} [LinearOrderedCommGroupWithZero Γ]
    {v : B → Valuation U Γ} {d : B → Γ} {A : B → Γ}

theorem step_dimension [FiniteDimensional (adjoin k (Set.range x)) M]
    (hv : ∀ i a, v i (algebraMap k U a) ≤ 1) (hs : ∀ i, Size p (v i) (d i))
    (hp : m.leadingCoeff p = 1) (hq : ∀ q, aeval x q = 0 ↔ p ∣ q)
    (hu : FreeAt k x (U.val ∘ u)) (hn : Fintype.card J = width (adjoin k (Set.range x)) U)
    (hw : ∀ i, u i ∈ sections k v hv A)
    [FiniteDimensional k (sections k v hv A)]
    [FiniteDimensional k (sections k v hv (fun i => A i * d i))] :
    finrank k (sections k v hv (fun i => A i * d i)) =
      width (adjoin k (Set.range x)) U + finrank k (sections k v hv A) := by
  have he : coeff (m.degree p) p = 1 := hp
  have hl : sections k v hv A ≤ sections k v hv (fun i => A i * d i) := by
    intro a ha
    have hh := section_mul hv hs A ha (m.degree p)
    rwa [he,mul_one] at hh
  have h₀ : p ≠ 0 := m.leadingCoeff_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  apply le_antisymm
  · exact increment_upper hl hp (fun q => (hq q).mp) (section_div hv hs A m h₀)
  rw [← hn]
  exact increment_lower hu (fun i => hl (hw i)) h₀ ((hq p).mpr (dvd_refl _))
    (fun a ha => section_mul hv hs A ha)

end Septic.Price

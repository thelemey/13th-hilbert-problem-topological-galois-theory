import Septic.PriceIncrement
import Septic.PriceSlope

/-! Записка 58. §2. Наклон размерностей после добавления одного фиксированного дивизора. -/
namespace Septic.Price
open MvPolynomial Finset Module IntermediateField
open scoped Classical
variable {k M ι J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {U : IntermediateField k M} {x : ι → M}
variable {V W : Submodule k U} {p : MvPolynomial ι U} {u : J → U}
variable {m : MonomialOrder ι} {Γ B : Type} [LinearOrderedCommGroupWithZero Γ]
    {v : B → Valuation U Γ} {d : B → Γ} {A : B → Γ}

theorem step_growth [FiniteDimensional (adjoin k (Set.range x)) M]
    (hv : ∀ i a, v i (algebraMap k U a) ≤ 1) (hs : ∀ i, Size p (v i) (d i))
    (hp : m.leadingCoeff p = 1) (hq : ∀ q, aeval x q = 0 ↔ p ∣ q)
    (hu : FreeAt k x (U.val ∘ u)) (hn : Fintype.card J = width (adjoin k (Set.range x)) U)
    (hw : ∀ i, u i ∈ sections k v hv A)
    (hf : ∀ t : ℕ, FiniteDimensional k (sections k v hv (fun i => A i * d i ^ t)))
    (t : ℕ) :
    finrank k (sections k v hv (fun i => A i * d i ^ (t+1))) =
      width (adjoin k (Set.range x)) U + finrank k (sections k v hv (fun i => A i * d i ^ t)) := by
  have he : coeff (m.degree p) p = 1 := hp
  have hd (i) : 1 ≤ d i := by
    have hh := (hs i).1 (m.degree p)
    rwa [he,map_one] at hh
  have hm (j) : u j ∈ sections k v hv (fun i => A i * d i ^ t) := by
    intro i
    exact (hw j i).trans (le_mul_of_one_le_right zero_le' (one_le_pow₀ (hd i)))
  have ht : (fun i => A i * d i ^ (t+1)) = (fun i => (A i * d i ^ t) * d i) := by
    funext i
    rw [pow_succ,mul_assoc]
  letI : FiniteDimensional k (sections k v hv (fun i => A i * d i ^ t)) := hf t
  letI : FiniteDimensional k (sections k v hv (fun i => (A i * d i ^ t) * d i)) := by
    rw [← ht];exact hf _
  rw [ht]
  exact step_dimension hv hs hp hq hu hn hm

theorem computed_width [FiniteDimensional (adjoin k (Set.range x)) M]
    (hv : ∀ i a, v i (algebraMap k U a) ≤ 1) (hs : ∀ i, Size p (v i) (d i))
    (hp : m.leadingCoeff p = 1) (hq : ∀ q, aeval x q = 0 ↔ p ∣ q)
    (hu : FreeAt k x (U.val ∘ u)) (hn : Fintype.card J = width (adjoin k (Set.range x)) U)
    (hw : ∀ i, u i ∈ sections k v hv A)
    (hf : ∀ t : ℕ, FiniteDimensional k (sections k v hv (fun i => A i * d i ^ t)))
    {D C₀ C₁ : ℕ}
    (hl : ∀ t : ℕ, t*D ≤ finrank k (sections k v hv (fun i => A i * d i ^ t)) + C₀)
    (hr : ∀ t : ℕ, finrank k (sections k v hv (fun i => A i * d i ^ t)) ≤ t*D + C₁) :
    D = width (adjoin k (Set.range x)) U := by
  have h := step_growth hv hs hp hq hu hn hw hf
  exact slope _ (fun t => (h t).le) (fun t => (h t).ge) hl hr

end Septic.Price

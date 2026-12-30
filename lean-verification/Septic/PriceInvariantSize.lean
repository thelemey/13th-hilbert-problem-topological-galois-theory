import Septic.PriceSections
import Septic.PriceAverage

/-! Записка 58. §2. Максимальные нормирования коэффициентов инвариантного уравнения сохраняются группой. -/
namespace Septic.Price
open MvPolynomial IntermediateField Module
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {n : ℕ} {x : Fin n → M}
variable {G : Type} [Group G] {σ : G →* (M ≃ₐ[k] M)} {τ : G →* (U ≃ₐ[k] U)}
    {L : G → Fin n → MvPolynomial (Fin n) k}

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {p : MvPolynomial (Fin n) U}
    {v : Valuation U Γ} {c : Γ}
open Finset

theorem act_term (g : G) (a : U) (t : Fin n →₀ ℕ) :
    ∃ r : MvPolynomial (Fin n) k,
      act τ L g (monomial t a) = C (τ g a) * MvPolynomial.map (algebraMap k U) r := by
  refine ⟨aeval (L g) (monomial t (1:k)),?_⟩
  rw [← act_base (L:=L) (τ:=τ) g (monomial t (1:k)),← act_const (L:=L) (τ:=τ) g a,← map_mul]
  rw [map_monomial,map_one,monomial_eq,monomial_eq,map_one,one_mul]

theorem act_bound (hv : ∀ a, v (algebraMap k U a) ≤ 1) (g : G)
    (h : ∀ t, v (τ g (coeff t p)) ≤ c) (s : Fin n →₀ ℕ) :
    v (coeff s (act τ L g p)) ≤ c := by
  rw [p.as_sum,map_sum,coeff_sum]
  apply v.map_sum_le
  intro t _
  obtain ⟨r,hr⟩ := act_term (L:=L) (τ:=τ) g (coeff t p) t
  rw [hr,coeff_C_mul,coeff_map,map_mul]
  exact (mul_le_of_le_one_right zero_le' (hv _)).trans (h t)

theorem invariant_size (he : ∀ g, act τ L g p = p)
    (hv : ∀ a, v (algebraMap k U a) ≤ 1) (g : G) {d : Γ}
    (hc : Size p v c) (hd : Size p (v.comap (τ g).toAlgHom.toRingHom) d) : c = d := by
  apply le_antisymm
  · obtain ⟨s,hs⟩ := hc.2
    rw [← hs]
    have hh := act_bound (L:=L) (τ:=τ) (p:=p) (c:=d) hv g hd.1 s
    rwa [he] at hh
  let w := v.comap (τ g).toAlgHom.toRingHom
  have hw (a) : w (algebraMap k U a) ≤ 1 := by
    change v (τ g (algebraMap k U a)) ≤ 1
    rw [(τ g).commutes]
    exact hv _
  have hx (t) : w (τ g⁻¹ (coeff t p)) ≤ c := by
    change v (τ g (τ g⁻¹ (coeff t p))) ≤ c
    rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    exact hc.1 _
  obtain ⟨s,hs⟩ := hd.2
  rw [← hs]
  have hh := act_bound (L:=L) hw g⁻¹ hx s
  rw [he] at hh
  exact hh

end Septic.Price

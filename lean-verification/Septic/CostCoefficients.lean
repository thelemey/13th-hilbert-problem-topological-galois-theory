import Septic.CostOrbit
import Septic.CostFree
import Septic.CostMinimum

/-! Записка 60. §4. Поле всех коэффициентов одной подстановки имеет степень не выше факториала. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p d : ℕ}
variable {m : ℕ} {t : Fin (m+1) → Ω}

open Polynomial
open scoped Nat

theorem root_permutation (hi : Function.Injective x) (hk : unorderedField k x ≤ K)
    (σ : Ω ≃ₐ[K] Ω) : ∃ e : Equiv.Perm (Fin n), ∀ i, σ (x i) = x (e i) := by
  let f := σ.toRingEquiv.toRingHom
  have he : pointsPolynomial univ (f ∘ x) = pointsPolynomial univ x := by
    rw [← points_map]
    ext i
    rw [coeff_map]
    exact σ.commutes (⟨_,hk (subset_adjoin k _ (Set.mem_range_self i))⟩ : K)
  have hh (i) : ∃ j, σ (x i) = x j := by
    rw [← point_roots,← he,point_roots]
    exact ⟨i,rfl⟩
  choose e he using hh
  have hj : Function.Injective e := fun a b hab =>
    hi (σ.injective (by rw [he,he,hab]))
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hj),he⟩

theorem cut_map (f : Ω →+* Ω) (t : Fin (m+1) → Ω) (a : Ω) :
    f (cut t a) = cut (f ∘ t) (f a) := by
  simp only [cut,map_sum,map_pow,map_mul,Function.comp_apply]

theorem Sol.conjugate (h : Sol x t) (hi : Function.Injective x)
    (hk : unorderedField k x ≤ K) (σ : Ω ≃ₐ[K] Ω) : Sol x (σ ∘ t) := by
  obtain ⟨e,he⟩ := root_permutation hi hk σ
  let f := σ.toRingEquiv.toRingHom
  have hf (i) : f (x i) = x (e i) := he i
  refine ⟨by simp [h.1],fun j => ?_⟩
  have hh := congrArg f (h.2 j)
  simp only [map_sum,map_pow,Function.comp_apply,cut_map,hf,map_zero] at hh
  exact (Equiv.sum_comp e (fun i => cut (f ∘ t) (x i) ^ (j.val+1))).symm.trans hh

theorem coefficient_field [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
    (hi : AlgebraicIndependent k x) (e : Fin m ⊕ Fin r ≃ Fin n) (hr : 0 < r) :
    ∃ (t : Fin (m+1) → Ω) (E : IntermediateField k Ω), Sol x t ∧
      unorderedField k x ≤ E ∧ (∀ j, t j ∈ E) ∧
      0 < extensionDegree (unorderedField k x) E ∧
      extensionDegree (unorderedField k x) E ≤ m ! := by
  let K := unorderedField k x
  obtain ⟨⟨t⟩,⟨f⟩⟩ := count_solutions hi e hr
  have he := orbit_degree (K:=K) (t:=t.val) (P:=fun s => Sol x s) f
    (fun σ => t.property.conjugate hi.injective le_rfl σ)
  rw [Fintype.card_perm,Fintype.card_fin] at he
  let L := adjoin K (Set.range t.val)
  refine ⟨t.val,L.restrictScalars k,t.property,?_,?_,?_⟩
  · exact fun a ha => L.algebraMap_mem (⟨a,ha⟩ : K)
  · exact fun j => subset_adjoin K _ (Set.mem_range_self j)
  rw [degree_restrict]
  exact he

end Septic.Cost

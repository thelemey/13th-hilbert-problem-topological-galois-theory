import Septic.CostFourier

/-! Записка 60. §2. Инвариантное пространство линейных форм порождается совместными собственными векторами. -/
namespace Septic.Cost
open Torus Finset Submodule
open scoped Classical
variable {A : Type} [CommGroup A] {k P : Type} [Field k] [Field P] [Algebra k P]
    {τ : A →* (P ≃ₐ[k] P)} {W : Submodule k P} {S : Finset A} {z : P}
    {q : ℕ} [NeZero q] (χ : RootCharacter k q)

theorem weight_span [CharZero k] (hW : ∀ a b, b ∈ W → τ a b ∈ W)
    (hq : ∀ g : A, g^q = 1) (S : Finset A) :
    span k (weightSpace χ τ W S) = W := by
  refine le_antisymm (span_le.mpr (fun _ hz => hz.1)) ?_
  induction S using Finset.induction_on with
  | empty => exact fun z hz => subset_span (show z ∈ weightSpace χ τ W ∅ from
      ⟨hz,by simp⟩)
  | @insert g S _ ih =>
    apply ih.trans
    apply span_le.mpr
    intro z hz
    let D := span k (weightSpace χ τ W (insert g S))
    have hm : (∑ r, component χ τ g z r) ∈ D := D.sum_mem fun r _ =>
      subset_span (component_mem χ hW hz g (hq g) r)
    rw [component_sum] at hm
    have hc := D.smul_mem (q:k)⁻¹ hm
    rw [Algebra.smul_def,map_inv₀,map_natCast,inv_mul_cancel_left₀] at hc
    · exact hc
    exact (by haveI : CharZero P := charZero_of_injective_algebraMap (algebraMap k P).injective
              exact Nat.cast_ne_zero.mpr (NeZero.ne _))

omit [NeZero q] in
theorem extract_weights {n : ℕ} {x : Fin n → P} {U : Set P}
    (hi : LinearIndependent k x) (hu : span k U = span k (Set.range x)) :
    ∃ y : Fin n → P, (∀ i, y i ∈ U) ∧ span k (Set.range y) = span k (Set.range x) := by
  obtain ⟨B,hb,hs,hl⟩ := exists_linearIndependent k U
  let L := span k (Set.range x)
  letI : Module.Finite k L := Module.Finite.span_of_finite k (Set.finite_range x)
  let v : B → L := fun b => ⟨b.val,show b.val ∈ span k (Set.range x) by
    rw [← hu,← hs];exact subset_span b.property⟩
  have hh : LinearIndependent k v := LinearIndependent.of_comp L.subtype hl
  letI : Finite B := hh.finite
  letI := Fintype.ofFinite B
  have he : Set.range ((↑) : B → P) = B := Subtype.range_coe
  have hc := finrank_span_eq_card hl
  rw [he,hs,hu,finrank_span_eq_card hi] at hc
  let e : Fin n ≃ B := Fintype.equivOfCardEq hc
  refine ⟨(↑) ∘ e,fun i => hb (e i).property,?_⟩
  rw [Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ,he,hs,hu]

end Septic.Cost

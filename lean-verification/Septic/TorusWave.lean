import Septic.TorusSigns
import Septic.UnorderedField

/-! Записка 57. §2. Степень многочлена Pₙ и перестановка его корней при смене знаков. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
open Polynomial

noncomputable def poly (y : Fin n → Ω) : Polynomial Ω := pointsPolynomial univ (wave y)

theorem wave_map {M : Type} [Field M] (j : Ω →+* M) (y : Fin n → Ω) (e : Bits n) :
    j (wave y e) = wave (j ∘ y) e := by
  simp only [wave,twist,map_sum,signed_map,Function.comp_apply]

theorem wave_shift (j : Ω →+* Ω) {a : Bits n} (hs : ∀ i, j (y i) = signed (a i) (y i))
    (e : Bits n) : j (wave y e) = wave y (e+a) := by
  simp only [wave,twist,map_sum,signed_map,hs,Pi.add_apply,signed_add]

theorem fixed_coeff (j : Ω →+* Ω) {a : Bits n} (hs : ∀ i, j (y i) = signed (a i) (y i))
    (d : ℕ) : j ((poly y).coeff d) = (poly y).coeff d :=
  points_invariant j (Equiv.addRight a) (wave_shift j hs) d

theorem poly_map {M : Type} [Field M] (j : Ω →+* M) (y : Fin n → Ω) :
    (poly y).map j = poly (j ∘ y) := by
  rw [poly,points_map,show j ∘ wave y = wave (j ∘ y) from funext (wave_map j y)]
  rfl

theorem poly_monic (y : Fin n → Ω) : (poly y).Monic := monic_prod_X_sub_C _ _

theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  unfold Bits
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem poly_degree (y : Fin n → Ω) : (poly y).natDegree = 2^n := by
  rw [poly,pointsPolynomial,natDegree_finset_prod_X_sub_C_eq_card,card_univ,bits_card]

theorem poly_roots (y : Fin n → Ω) (w : Ω) : (poly y).eval w = 0 ↔ ∃ e, wave y e = w := by
  simp only [poly,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff,mem_univ,
    true_and,sub_eq_zero]
  exact exists_congr fun _ => eq_comm

theorem poly_ring (k : Type) [Field k] [Algebra k Ω] (y : Fin n → Ω) (d : ℕ) :
    (poly y).coeff d ∈ Algebra.adjoin k (Set.range y) := by
  let R := Algebra.adjoin k (Set.range y)
  have he (e : Bits n) : wave y e ∈ R := by
    refine R.sum_mem fun i _ => ?_
    have hi : y i ∈ R := Algebra.subset_adjoin (Set.mem_range_self i)
    unfold twist signed
    split
    · exact hi
    exact R.neg_mem hi
  let P : Polynomial R := ∏ e : Bits n, (X-C (⟨wave y e,he e⟩ : R))
  have hp : P.map R.val.toRingHom = poly y := by
    simp [P,Polynomial.map_prod,poly,pointsPolynomial]
  rw [← hp,coeff_map]
  exact (P.coeff d).property

end Septic.Torus

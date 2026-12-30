import Septic.PriceBundle
import Septic.PriceDegree
import Septic.PriceInvariantSize
import Septic.PriceScale

/-! Записка 58. §2. Получение инвариантного дивизора с ненулевым сечением из главного уравнения. -/
namespace Septic.Price
open MvPolynomial IntermediateField Module
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {n : ℕ} {x : Fin n → M}
variable {G : Type} [Group G] {σ : G →* (M ≃ₐ[k] M)} {τ : G →* (U ≃ₐ[k] U)}
    {L : G → Fin n → MvPolynomial (Fin n) k}
open Finset
variable {p : MvPolynomial (Fin n) U} {z a : U}

theorem shifted_value (ha : a ≠ 0) (w : Point k U) :
    WithZero.exp (shifted k z a w.val) = w.val a * max 1 (w.val z) := by
  rw [shifted_at,placeOrder,sub_neg_eq_add,WithZero.exp_add,exp_pole,
    WithZero.exp_log (val_ne_zero _ ha),mul_comm]

theorem invariant_shift (he : ∀ g, act τ L g (C a * p) = C a * p) (ha : a ≠ 0)
    (hd : ∀ w : Point k U, Size p w.val (max 1 (w.val z))) (g : G) (w : Point k U) :
    shifted k z a (translate (τ g) w).val = shifted k z a w.val := by
  apply WithZero.exp_injective
  rw [shifted_value ha,shifted_value ha]
  exact (invariant_size he w.property.2 g ((hd w).scale a)
    ((hd (translate (τ g) w)).scale a)).symm

theorem divisor_from_equation [IsAlgClosed k] [CharZero M]
    [FiniteDimensional (adjoin k (Set.range x)) M]
    (hi : AlgebraicIndependent k x) (h : CurveField k U)
    (hp : p ≠ 0) (hq : ∀ q, aeval x q = 0 ↔ p ∣ q)
    (he : ∀ g, act τ L g p = p) : Bundle τ (finrank (adjoin k (Set.range x)) M) := by
  let m : MonomialOrder (Fin n) := MonomialOrder.lex
  obtain ⟨q,a,ha,rfl,hl,hr⟩ := scale m hp
  obtain ⟨z,hz⟩ := max_poles h hl
  obtain ⟨S,hs,hS⟩ := h.support {z,a}
  have hz' := hS z (by simp)
  have ha' := hS a (by simp)
  let P := adjoin k (Set.range x)
  let R := adjoin P (U : Set M)
  have hd : mapDegree S id z = finrank P R :=
    pole_degree hi h hl (fun t => (hq t).trans (hr t)) hz hs hz'
  rw [← finrank_mul_finrank P R M,← hd]
  refine Bundle.multiple ⟨shifted k z a,S,shifted_support hs hz' ha',
    shifted_degree h hs ha' z,invariant_shift he ha hz,a,ha,?_⟩ _
  intro w
  rw [shifted_at]
  omega

end Septic.Price

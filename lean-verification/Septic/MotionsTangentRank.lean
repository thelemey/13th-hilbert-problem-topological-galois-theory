import Septic.MotionsTangentBound

/-! Записка 61. §6. Ранг дифференциала при тождественной подстановке до факторизации по аффинным преобразованиям. -/
namespace Septic.Motions
open Polynomial Module
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n m d : ℕ}
    {x : Fin n → M} {f Q : M[X]} {D : Derivation k M M}

variable [CharZero M]

theorem Family.tangent_rank (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0) (hd : 0 < d) :
    finrank M (LinearMap.ker (tangent k x d)) = m+d+1-n ∧
    finrank M (LinearMap.range (tangent k x d)) = min n (m+d+1) := by
  obtain ⟨hfin,hr⟩ := direction_dimension h.basis
  letI : FiniteDimensional M (degreeLT M (d+1)) :=
    FiniteDimensional.of_injective _ (degreeLTEquiv M (d+1)).injective
  have ht := (tangent k x d).finrank_range_add_finrank_ker
  change _ + _ = finrank M (Derivation k M M × degreeLT M (d+1)) at ht
  rw [finrank_prod,hr,(degreeLTEquiv M (d+1)).finrank_eq,finrank_pi,
    Fintype.card_fin] at ht
  have hl := (LinearMap.range (tangent k x d)).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hl
  have hh := h.tangent_bound hi hx hd
  omega

theorem Family.tangent_onto (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0) (hd : 0 < d)
    (hr : n-1-d ≤ m) : Function.Surjective (tangent k x d) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [(h.tangent_rank hi hx hd).2,finrank_pi,Fintype.card_fin]
  omega

end Septic.Motions

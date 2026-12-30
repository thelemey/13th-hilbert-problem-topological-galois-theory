import Septic.MotionsTheoremOne

/-! Записка 61. §5. При равенстве рангов линейное отображение (3) становится изоморфизмом. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {i j : Fin n} {y : Fin n → M}
variable [CharZero M]

open Module
theorem Family.equality (h : Family k n m f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) (hp : 0 < P.natDegree)
    (hr : rank k (values x P) = min m (n-1-P.natDegree)) (hl : P.natDegree < n) :
    ∃ e : directions k (values x P) ≃ₗ[M] degreeLT M (m+P.natDegree+1-n),
      ∀ D, flow D.val n f P = f * (e D).val := by
  obtain ⟨Q,hq,he⟩ := h.motion_quotient hi hx hp
  let a := degreeLTEquiv M (m+P.natDegree+1-n)
  letI : FiniteDimensional M (degreeLT M (m+P.natDegree+1-n)) :=
    FiniteDimensional.of_injective _ a.injective
  letI := (direction_dimension h.basis).1
  have ht := lost h.basis (values x P)
  change rank k (values x P) + finrank M (directions k (values x P)) = m at ht
  have hd : finrank M (directions k (values x P)) = finrank M (degreeLT M (m+P.natDegree+1-n)) := by
    rw [a.finrank_eq,finrank_pi,Fintype.card_fin]
    omega
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hq
  exact ⟨LinearEquiv.ofBijective Q ⟨hq,hs⟩,he⟩

theorem Family.prescribe (h : Family k n m f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) (hp : 0 < P.natDegree)
    (hr : rank k (values x P) = min m (n-1-P.natDegree)) (hl : P.natDegree < n)
    (hq : Q.natDegree < m+P.natDegree+1-n) :
    ∃! D : directions k (values x P), flow D.val n f P = f * Q := by
  obtain ⟨e,he⟩ := h.equality hi hx hp hr hl
  have hm : Q ∈ degreeLT M (m+P.natDegree+1-n) := by
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hq)
  let u := e.symm ⟨Q,hm⟩
  have hu : flow u.val n f P = f * Q := by rw [he];simp [u]
  refine ⟨u,hu,?_⟩
  intro v hv
  apply e.injective
  apply Subtype.ext
  exact mul_left_cancel₀ h.monic.ne_zero
    ((he v).symm.trans (hv.trans (hu.symm.trans (he u))))

end Septic.Motions

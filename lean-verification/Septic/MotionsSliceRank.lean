import Septic.MotionsPinnedRows
import Septic.MotionsTangentRank

/-! Записка 61. §6. Полный ранг n−2 и точная размерность ядра после устранения двух аффинных направлений. -/
namespace Septic.Motions
open Polynomial Module
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n m d : ℕ}
    {x : Fin n → M} {f Q : M[X]} {D : Derivation k M M}
variable {i j : Fin n} {W : Type} [AddCommGroup W] [Module M W]

theorem slice_dimension [FiniteDimensional M W] {A : W →ₗ[M] (Fin n → M)}
    (ha : Function.Surjective A) (hj : x j ≠ x i) :
    finrank M (LinearMap.range (sliceMap A x i j)) = n-2 ∧
    finrank M (LinearMap.ker (sliceMap A x i j)) = finrank M W - n := by
  have hn : i ≠ j := fun h => hj (congrArg x h.symm)
  have he : finrank M (LinearMap.ker (anchors M i j)) = n-2 := by
    have hh := anchors_dimension (A:=LinearMap.id) (M:=M) hn (Function.surjective_id)
    rw [finrank_pi,Fintype.card_fin] at hh
    exact hh
  have hl := (sliceMap A x i j).finrank_range_add_finrank_ker
  rw [pinned_range ha hj,he,anchors_dimension hn ha] at hl
  have h2 : 2 ≤ n := by
    have hne : i.val ≠ j.val := fun h => hn (Fin.ext h)
    omega
  rw [pinned_range ha hj,he]
  omega

set_option maxHeartbeats 600000 in
theorem Family.slice_rank [CharZero M] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0) (hd : 0 < d)
    (hr : n-1-d ≤ m) (hj : x j ≠ x i) :
    finrank M (LinearMap.range (sliceMap (tangent k x d) x i j)) = n-2 ∧
    finrank M (LinearMap.ker (sliceMap (tangent k x d) x i j)) = m+d+1-n := by
  obtain ⟨hfin,ht⟩ := direction_dimension h.basis
  letI : FiniteDimensional M (degreeLT M (d+1)) :=
    FiniteDimensional.of_injective _ (degreeLTEquiv M (d+1)).injective
  have he : finrank M (Variations k M d) = m+d+1 := by
    change finrank M (Derivation k M M × degreeLT M (d+1)) = _
    rw [finrank_prod,ht,(degreeLTEquiv M (d+1)).finrank_eq,finrank_pi,Fintype.card_fin]
    omega
  rw [← he]
  exact slice_dimension (h.tangent_onto hi hx hd hr) hj

end Septic.Motions

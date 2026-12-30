import Septic.MotionsOrbitPull

/-! Записка 61. §6. Усреднение по группе с одновременным устранением переносов. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}

noncomputable def basedAverage (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k :=
  (Fintype.card G : k)⁻¹ • ∑ g : G, (basedPull (k:=k) i g).toLinearMap

theorem basedAverage_apply (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (P : MvPolynomial (Fin n) k) : basedAverage G i P =
      (Fintype.card G : k)⁻¹ • ∑ g : G, basedPull i g P := by
  simp [basedAverage,LinearMap.sum_apply]

theorem basedAverage_fixed (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (P : MvPolynomial (Fin n) k) : OrbitFixed G i (basedAverage G i P) := by
  intro g
  rw [basedAverage_apply,map_smul,map_sum]
  simp only [basedPull_comp]
  exact congrArg (fun z => (Fintype.card G : k)⁻¹ • z)
    (Equiv.sum_comp (Equiv.mulLeft g) (fun h => basedPull i h P))

theorem OrbitFixed.average [CharZero k] (h : OrbitFixed G i P) : basedAverage G i P = P := by
  have hn : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [basedAverage_apply]
  unfold OrbitFixed at h
  simp only [h,sum_const,card_univ]
  rw [← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ hn]

theorem basedAverage_degree (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (hp : P.IsHomogeneous a) : (basedAverage G i P).IsHomogeneous a := by
  rw [basedAverage_apply]
  exact (homogeneousSubmodule (Fin n) k a).smul_mem _ (IsHomogeneous.sum _ _ _
    (fun g _ => basedPull_homogeneous i g hp))

theorem OrbitFixed.average_mul (h : OrbitFixed G i P) (Q : MvPolynomial (Fin n) k) :
    basedAverage G i (Q*P) = basedAverage G i Q * P := by
  unfold OrbitFixed at h
  simp only [basedAverage_apply,map_mul,h,smul_mul_assoc,sum_mul]

theorem basedAverage_origin (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (Q : MvPolynomial (Fin n) k) : basedAverage G i (Q*X i) = 0 := by
  simp [basedAverage_apply,basedPull]

end Septic.Motions

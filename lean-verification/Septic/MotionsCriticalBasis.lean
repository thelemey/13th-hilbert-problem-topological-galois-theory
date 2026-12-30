import Septic.MotionsCritical
import Septic.MotionsVelocities

/-! Записка 61. §5. Критические значения образуют базис трансцендентности, их скорости задаются однозначно и произвольно. -/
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
namespace Family
variable (h : Family k n m f) {u : Fin m → M}
    (hu : Function.Injective u) (hr : ∀ l, (critical n f).IsRoot (u l))
include h hu hr

theorem critical_coordinates :
    Function.Bijective (velocities k (target n f ∘ u)) := by
  obtain ⟨hd,he⟩ := direction_dimension h.basis
  have hh : finrank M (Derivation k M M) = finrank M (Fin m → M) := by
    rw [he,finrank_pi,Fintype.card_fin]
  suffices hi : Function.Injective (velocities k (target n f ∘ u)) from
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hh).mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro D hD
  apply h.trivial
  have hz : (0:M) ∉ Set.range u := by
    rintro ⟨i,hi⟩
    exact h.critical_ne (hr i) hi
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (Fin.cons_injective_of_injective hz hu)
  · intro l
    cases l using Fin.cases with
    | zero => rw [Fin.cons_zero];exact h.diff_zero _
    | succ i =>
      have ht : D (target n f (u i)) = 0 := congrFun hD i
      rw [speed D (hr i) (h.critical_ne (hr i)),div_eq_zero_iff] at ht
      rw [Fin.cons_succ]
      exact ht.resolve_right (pow_ne_zero n (h.critical_ne (hr i)))
  rw [Fintype.card_fin]
  exact Nat.lt_succ_of_le (h.diff_bound D)

theorem critical_basis : IsTranscendenceBasis k (target n f ∘ u) := by
  have hs := (h.critical_coordinates hu hr).surjective
  have ha : AlgebraicIndependent k (target n f ∘ u) := by
    apply independent_of_coordinates
    choose d hd using fun j => hs (fun l => if l = j then 1 else 0)
    exact ⟨d,fun l j => congrFun (hd j) l⟩
  exact ha.isTranscendenceBasis_of_trdeg_le_of_finite h.basis.cardinalMk_eq_trdeg.ge

end Family

end Septic.Motions

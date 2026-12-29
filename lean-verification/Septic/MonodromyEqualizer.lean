import Septic.MonodromyTrace

/-! Записка 53. §6. Два совместимых вложения совпадают тогда и только тогда, когда совпадают ограничения на ядре усреднения. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}

variable {E : IntermediateField k M}
  {π : A7 ≃* (M ≃ₐ[E] M)} {z : E} {δ : Derivation k E E}
  {ρ : A7 →* (X ≃ₐ[k] X)} {N : IntermediateField k X} {n : ℕ}

variable [CharZero k] [CharZero X] [CharZero M] [IsAlgClosed k] [IsGalois E M]
    (h : CurveField k M) (ha : Adapted d δ z) (hp : Compatible π u v)
include h ha hp

theorem slice_detect :
    (∀ w, sliceForms u π d z w = sliceForms v π d z w) ↔ u = v := by
  constructor
  · intro he
    have hh : difference u v z.val (nt π d) = 0 :=
      LinearMap.ext (fun w => sub_eq_zero.mpr (he w))
    by_contra ht
    have hl := (unequal_rank π h ha hp ht).1
    rw [hh,LinearMap.range_zero,finrank_bot] at hl
    omega
  · rintro rfl w
    rfl

theorem relative_detect (hu : ∀ g a, ρ g (u a) = u (π g a))
    (hv : ∀ g a, ρ g (v a) = v (π g a))
    (hr : algebraicClosure N X = ⊥) (hn : Algebra.trdeg k N = n)
    (hf : ∀ g a, a ∈ N → ρ g a = a) :
    (∀ w, relative N (sliceForms u π d z w) =
      relative N (sliceForms v π d z w)) ↔ u = v := by
  rw [← slice_detect h ha hp]
  exact ⟨fun he w => relative_sum h ha hu hv hr hn hf
      (Submodule.mem_sup_left ⟨w,rfl⟩) (Submodule.mem_sup_right ⟨w,rfl⟩) (he w),
    fun he w => congrArg (relative N) (he w)⟩

end Septic.Monodromy

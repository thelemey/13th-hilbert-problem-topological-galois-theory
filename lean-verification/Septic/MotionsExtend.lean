import Septic.MotionsNormalize

/-! Записка 61. §7. Оценка числа параметров после присоединения одного скаляра к полю кривой. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
    {D : IntermediateField k M}

theorem in_field {d : ℕ} (ht : Algebra.trdeg k D ≤ d) (hy : ∀ i, y i ∈ D) :
    rank k y ≤ d := by
  have he : adjoin k (Set.range y) ≤ D := adjoin_le_iff.mpr
    (by rintro _ ⟨i,rfl⟩;exact hy i)
  have hc := (trdeg_le_of_injective (inclusion he) (inclusion he).injective).trans ht
  rwa [← cast_rank,Nat.cast_le] at hc

theorem extra_scalar (hd : Algebra.trdeg k D = 1) (p : M) :
    Algebra.trdeg k (D⟮p⟯.restrictScalars k) ≤ 2 := by
  letI : FaithfulSMul D D⟮p⟯ :=
    (faithfulSMul_iff_algebraMap_injective D D⟮p⟯).mpr (algebraMap D D⟮p⟯).injective
  change Algebra.trdeg k D⟮p⟯ ≤ 2
  have ht := trdeg_generators D (fun _ : Unit => p)
  rw [Set.range_const,Cardinal.mk_fintype,Fintype.card_unit,Nat.cast_one] at ht
  rw [← trdeg_add_eq k D,hd]
  exact (add_le_add le_rfl ht).trans (by norm_num)

theorem quadratic_rank (hd : Algebra.trdeg k D = 1) (hy : ∀ i, y i ∈ D) (p : M) :
    rank k (fun i => (y i)^2 - p*y i) ≤ 2 := by
  apply in_field (D:=D⟮p⟯.restrictScalars k) (by rw [Nat.cast_ofNat];exact extra_scalar hd p)
  intro i
  have hm : y i ∈ D⟮p⟯ := D⟮p⟯.algebraMap_mem (⟨y i,hy i⟩ : D)
  exact sub_mem (pow_mem hm _) (mul_mem (mem_adjoin_simple_self D p) hm)

theorem quadratic_nonconstant (hy : Function.Injective y) (p : M) :
    ∃ i j, (y i)^2 - p*y i ≠ (y j)^2 - p*y j := by
  by_contra! h
  have he (i j : Label) (hh : i ≠ j) : y i + y j = p := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (y i-y j)*(y i+y j-p) = 0 by
      linear_combination h i j)).resolve_left
    exact sub_ne_zero.mpr (hy.ne hh)
  exact (by decide : (1:Label) ≠ 2) (hy (add_left_cancel
    ((he 0 1 (by decide)).trans (he 0 2 (by decide)).symm)))

end Septic.Motions

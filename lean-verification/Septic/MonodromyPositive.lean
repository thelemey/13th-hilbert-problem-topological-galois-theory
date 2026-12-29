import Septic.MonodromyComparison
import Septic.MonodromyDouble

/-! Записка 53. Обе оценки для положительной части и её полулинейно сопряжённого образа. -/
namespace Septic.Monodromy
open Finset MulAction Module
open scoped Classical
variable {k Γ ι V W : Type} [Field k] [Group Γ] [Fintype Γ] [Fintype ι]
    [MulAction Γ ι] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {U U' : Submodule k V} {T : Γ →* (V ≃ₗ[k] V)} (c : Conjugate U U')

variable [FiniteDimensional k V] (P : Γ →* (U ≃ₗ[k] U))
    (ha : ∀ g (x : U), (P g x).val = T g x.val)
    (hc : ∀ g x, c.op (T g x) = T g (c.op x))
include c

theorem Conjugate.dimension : 2 * finrank k U ≤ finrank k V := by
  rw [← finrank_top k V]
  exact c.double (fun _ _ => trivial) U.subtype Subtype.val_injective
    (fun x => x.property) (fun _ => trivial)

include ha hc

omit [Fintype Γ] in
theorem Conjugate.twice_defect (g : Γ) : 2 * defect P g ≤ defect T g := by
  let R := LinearMap.range (changeMap P g)
  let L := U.subtype.comp R.subtype
  apply c.double (S:=LinearMap.range (changeMap T g)) _ L
    (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun x => x.val.property)
  · intro x
    obtain ⟨y,hy⟩ := x.property
    refine ⟨y.val,?_⟩
    change T g y.val - y.val = x.val.val
    rw [← ha,← hy]
    rfl
  · rintro _ ⟨x,rfl⟩
    refine ⟨c.op x,?_⟩
    change T g (c.op x) - c.op x = c.op (T g x - x)
    rw [map_sub,hc]

theorem Conjugate.two_bounds [CharZero k] [Nontrivial ι] [FiniteDimensional k W]
    (A : ι → W →ₗ[k] U) (hp : ∀ g i w, P g (A i w) = A (g • i) w)
    (ht : IsMultiplyPretransitive Γ ι 2)
    (hs : ∀ i j, i ≠ j → ∀ z, A i z = A j z → z = 0)
    (hw : 136 ≤ finrank k W) (g : Γ) :
    272 * (Fintype.card ι - 1) ≤ finrank k V ∧
    272 * (Fintype.card ι - Nat.card (Cycles (MulAction.toPerm g : Equiv.Perm ι))) ≤ defect T g := by
  have hh (n : ℕ) : 272 * n ≤ 2 * (n * finrank k W) := by
    rw [mul_comm n,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨(hh _).trans ((Nat.mul_le_mul_left 2 (dimension_double A P hp ht hs)).trans c.dimension),
    (hh _).trans ((Nat.mul_le_mul_left 2 (defect_double A P hp ht hs g)).trans
      (c.twice_defect P ha hc g))⟩

end Septic.Monodromy

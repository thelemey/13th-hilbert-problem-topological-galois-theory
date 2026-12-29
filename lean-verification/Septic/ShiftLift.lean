import Septic.ShiftParameters
import Septic.EmbeddingSpeed
import Septic.CurveEvaluation

/-! Записка 49, §7. Поднимаем сдвиги первого модуля
в автоморфизмы, тождественные на поле кривой D. -/
namespace Septic.ConstantCurve
open IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M]
    {p q : M} {D : IntermediateField k M}

open Polynomial

theorem relative_top (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3) :
    Algebra.trdeg D M = 2 := by
  apply (Cardinal.add_right_inj_of_lt_aleph0 (Cardinal.nat_lt_aleph0 1)).mp
  have he := trdeg_add_eq k D (A := M)
  rw [hd,hm,add_comm] at he
  norm_num
  exact he

theorem shift_lift [IsAlgClosed M] (hi : AlgebraicIndependent D ![p,q])
    (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3) (i : ℕ) :
    ∃ σ : M ≃ₐ[k] M, σ p = shifted p q i ∧ σ q = q ∧ ∀ x ∈ D, σ x = x := by
  let B := D⟮q⟯
  have hp : Transcendental B p := by
    have hh := hi.transcendental_adjoin (s := {1}) (i := 0) (by simp)
    rw [Set.image_singleton] at hh
    exact IntermediateField.transcendental_adjoin_iff.mpr hh
  have hq : Transcendental D q := hi.transcendental 1
  have hb : Algebra.trdeg B M = 1 := by
    have hh := trdeg_add_eq D B (A := M)
    rw [show Algebra.trdeg D B = 1 from trdeg_singleton hq,relative_top hd hm,add_comm] at hh
    apply (Cardinal.add_right_inj_of_lt_aleph0 (Cardinal.nat_lt_aleph0 1)).mp
    norm_num
    exact hh
  have ht : Transcendental B (shifted p q i) := by
    intro he
    have hh : IsAlgebraic B ((i:M)*q) :=
      isAlgebraic_algebraMap (⟨_,B.mul_mem (B.natCast_mem i) (mem_adjoin_simple_self D q)⟩ : B)
    exact hp (by simpa only [shifted,add_sub_cancel_right] using he.sub hh)
  obtain ⟨σ,hσ⟩ := Curve.transport hb hp ht
    (aeval p : B[X] →ₐ[B] M).toRingHom (aeval (shifted p q i) : B[X] →ₐ[B] M).toRingHom
    (fun _ => rfl) (fun _ => rfl)
  let e := AlgEquiv.ofBijective σ (InvariantForm.onto hb σ)
  letI : IsScalarTower k B M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨e.restrictScalars k,?_,σ.commutes (⟨q,mem_adjoin_simple_self D q⟩ : B),?_⟩
  · change σ p = shifted p q i
    simpa using hσ X
  intro x hx
  exact σ.commutes (⟨x,B.algebraMap_mem (⟨x,hx⟩ : D)⟩ : B)

end Septic.ConstantCurve

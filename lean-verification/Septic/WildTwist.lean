import Septic.WildGalois

/-! Записка 56. §3. Перенос дифференциалов при изоморфизме со скрученным действием на константах. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical WithZero KaehlerDifferential
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (e : L ≃+* K) (θ : k ≃+* k)
    (he : ∀ a, e (algebraMap k L a) = algebraMap k K (θ a))

include he in
theorem pull_derivation (d : Derivation k K K) :
    ∃ δ : Derivation k L L, ∀ x, e (δ x) = d (e x) := by
  let δ : Derivation k L L :=
    { toFun := fun x => e.symm (d (e x))
      map_add' := fun x y => by simp
      map_smul' := fun a x => by
        change e.symm (d (e (a • x))) = a • e.symm (d (e x))
        apply e.injective
        rw [e.apply_symm_apply,Algebra.smul_def,map_mul,he,d.leibniz,d.map_algebraMap,
          smul_zero,add_zero,smul_eq_mul,Algebra.smul_def,map_mul,he,e.apply_symm_apply]
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by simp [Derivation.leibniz,smul_eq_mul] }
  exact ⟨δ,fun x => e.apply_symm_apply _⟩

theorem twist_symm (h : ∀ a, e (algebraMap k L a) = algebraMap k K (θ a)) (a : k) :
    e.symm (algebraMap k K a) = algebraMap k L (θ.symm a) := by
  rw [RingEquiv.symm_apply_eq,h,θ.apply_symm_apply]

variable [CharP L 17] [IsAlgClosed k] (H : CurveField k L)
include he H

theorem twist_map :
    ∃ T : Ω[L⁄k] →+ Ω[K⁄k], ∀ x y : L, T (x • D k L y) = e x • D k K (e y) := by
  obtain ⟨t,ht⟩ := has_coordinate H
  obtain ⟨δ,hδ⟩ := normalized_derivation H ht
  let T : Ω[L⁄k] →+ Ω[K⁄k] :=
    { toFun := fun ω => e (δ.liftKaehlerDifferential ω) • D k K (e t)
      map_zero' := by simp
      map_add' := fun _ _ => by simp [add_smul] }
  refine ⟨T,fun x y => ?_⟩
  apply test_equal
  intro d
  obtain ⟨r,hr⟩ := pull_derivation e θ he d
  have hh := congrArg r.liftKaehlerDifferential (normalized_evaluation H hδ (D k L y))
  simp only [map_smul,Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul] at hh
  change d.liftKaehlerDifferential
    (e (δ.liftKaehlerDifferential (x • D k L y)) • D k K (e t)) = _
  rw [map_smul,map_smul,smul_eq_mul x,map_smul,Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D,
    smul_eq_mul,smul_eq_mul,← hr,← hr,hh,map_mul,map_mul,mul_assoc]

end Septic.Wild

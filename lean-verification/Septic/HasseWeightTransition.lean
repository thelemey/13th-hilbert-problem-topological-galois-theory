import Septic.HasseLocalPowerBasis

/-! Записка 55. §§3–4. Переход на вторую карту и полное описание обеих решёток через вес клина. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges
open Pic Ninety IntermediateField Polynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17] [IsAlgClosed k]
    (m : Cover k t z) {x : Exterior M four}

omit [CharP k 17] [IsAlgClosed k] in
theorem scale_wedge (t : M) (z : Label → M) (I : Parts four) :
    powerWedge (fun i => z i/t) I = (t^partWeight I)⁻¹ • powerWedge z I := by
  apply (bidual M four).injective
  apply LinearMap.ext
  intro F
  change F (powerWedge _ I) = F (_ • _)
  rw [map_smul,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  exact scaled_columns (test F) I t z

omit [CharP k 17] [IsAlgClosed k] in
theorem scale_coefficient (hi : Function.Injective z) (ht : t ≠ 0) (I : Parts four)
    (x : Exterior M four) :
    coefficient (fun i => z i/t) I x = t^partWeight I * coefficient z I x := by
  have hz : Function.Injective (fun i => z i/t) :=
    fun _ _ h => hi ((div_left_inj' ht).mp h)
  have he : coefficient (fun i => z i/t) I = t^partWeight I • coefficient z I := by
    apply eval_injective hz
    funext J
    change coefficient _ I (powerWedge (fun i => z i/t) J) =
      (t^partWeight I • coefficient z I) (powerWedge (fun i => z i/t) J)
    rw [on_section hz,LinearMap.smul_apply,scale_wedge,map_smul,on_section hi]
    split
    · subst J
      rw [smul_eq_mul,smul_eq_mul,mul_one,mul_inv_cancel₀ (pow_ne_zero _ ht)]
    rw [smul_zero,smul_zero]
  rw [he,LinearMap.smul_apply,smul_eq_mul]

include m in
theorem weight_transition (hv : 1 < w.val t) (x : Exterior M four) :
    IntegralAt w.val x ↔ ∀ I, w.val (t^partWeight I * coefficient z I x) ≤ 1 := by
  have ht : t ≠ 0 := by rintro rfl;simp at hv
  rw [infinite_power_basis m hv]
  simp only [scale_coefficient m.roots.inj ht]


end Wedges

end Septic.HasseWitt

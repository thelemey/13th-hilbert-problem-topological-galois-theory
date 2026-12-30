import Septic.CurveIndexTrinomialFactor
import Septic.CurveIndexBaseFromRatio

/-! Записка 04. §4. Поле проективных отношений совпадает со всем полем упорядоченных меток. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M]
open Equiv MulAction Ninety
variable {z : Label → M}
variable [CharZero M] (m : PencilModel k j s z)
include m

def ratios (z : Label → M) := fun i => z i / z 0

omit [CharZero M] in
theorem PencilModel.ratio_power (i : Label) :
    z i / z 0 = (ratios (lifted j z) i)^j := by
  obtain ⟨hu,hv⟩ := lift_coefficients j m.ne
  change z i / z 0 = (lifted j z i / lifted j z 0)^j
  rw [← m.mark i,← m.mark 0,mark_ratio _ hu hv]

omit [CharZero M] in
theorem PencilModel.ratio_seven (i : Label) :
    (z i+1)/(z 0+1) = (ratios (lifted j z) i)^7 := by
  rw [← m.mark i,← m.mark 0]
  exact shifted_ratio (lift_coefficients j m.ne).2
    ((pencil_at m.roots i).lift_root m.shape m.ne)
    ((pencil_at m.roots 0).lift_root m.shape m.ne)

theorem PencilModel.base :
    baseFromRatio j (ratios (lifted j z) 1) = z 0 :=
  base_from_ratio ((pencil_at m.roots 0).nonzero m.ne)
    ((pencil_at m.roots 0).shift (by rcases m.shape with rfl|rfl <;> decide))
    (m.inj.ne (by decide : (1:Label) ≠ 0)) (m.ratio_power 1) (m.ratio_seven 1)

theorem PencilModel.projective :
    adjoin k (Set.range (ratios (lifted j z))) = ⊤ := by
  let r := ratios (lifted j z)
  let L := adjoin k (Set.range r)
  have hr (i) : r i ∈ L := subset_adjoin k _ ⟨i,rfl⟩
  have hb : z 0 ∈ L := by
    rw [← m.base,baseFromRatio]
    have hh := L.toSubalgebra.pow_mem (hr 1) 7
    exact L.div_mem (L.sub_mem L.one_mem hh)
      (L.sub_mem hh (L.toSubalgebra.pow_mem (hr 1) j))
  apply top_unique
  rw [← m.gen]
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  rw [(div_eq_iff ((pencil_at m.roots 0).nonzero m.ne)).mp (m.ratio_power i)]
  exact L.mul_mem (L.toSubalgebra.pow_mem (hr i) _) hb

end Septic.CurveIndex

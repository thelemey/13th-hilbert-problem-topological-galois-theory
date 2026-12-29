import Septic.HasseResidueFrame

/-! Записка 55. §§3–4. Локальный базис в каждом конечном слое, включая все точки ветвления. -/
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

def Descended (k : Type) [Field k] [Algebra k M] (t : M) (z : Label → M)
    (x : Exterior M four) := ∀ I, coefficient z I x ∈ k⟮t⟯

include m

omit [CharP M 17] in
theorem cancel_pole (hv : Value w t a) {p : M} (hp : p ∈ k⟮t⟯)
    (hb : w.val (delta z * p) ≤ 1) : w.val p ≤ 1 := by
  by_contra! h
  have hn : p ≠ 0 := by rintro rfl;simp at h
  have hl := order_nonneg _ hb
  rw [order_mul _ (delta_ne_zero m.roots.inj) hn] at hl
  obtain ⟨_,he,hd⟩ := m.finite_index hv
  have ho := order_of_pole _ h
  have hu := Polynomial.rootMultiplicity_le_one_of_separable (disc_separable k) a
  let A := k⟮t-algebraMap k M a⟯
  have hh : t ∈ A := by simpa using A.add_mem (mem_adjoin_simple_self k _) (A.algebraMap_mem a)
  have hdiv := w.property.rational_order
    (show placeOrder w.val (t-algebraMap k M a) ≠ 0 by omega) (adjoin_simple_le_iff.mpr hh hp)
  have hi : placeOrder w.val (t-algebraMap k M a) = 2 := by omega
  rw [hi] at hdiv
  omega

theorem finite_power_basis (hv : w.val t ≤ 1) (hr : Descended k t z x) :
    IntegralAt w.val x ↔ ∀ I, w.val (coefficient z I x) ≤ 1 := by
  have hz (i) := finite_root (m.roots.roots i) hv
  refine ⟨fun hx I => ?_,integral_of_coeffs m.roots.inj hz⟩
  obtain ⟨a,ha⟩ := value_exists m.properties.1 hv
  apply cancel_pole m ha (hr I)
  rw [coefficient,LinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (delta_ne_zero m.roots.inj)]
  exact cofactor_bound hx hz I

theorem infinite_power_basis (hv : 1 < w.val t) (x : Exterior M four) :
    IntegralAt w.val x ↔ ∀ I, w.val (coefficient (fun i => z i/t) I x) ≤ 1 := by
  obtain ⟨u,hu,_,hi⟩ := (m.infinite hv).2.2
  exact residue_basis hu hi x


end Wedges

end Septic.HasseWitt

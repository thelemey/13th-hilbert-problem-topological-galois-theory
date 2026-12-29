import Septic.MonodromyInvariant

/-! Записка 53. Ранг разности на любом дополнении к формам с фактор-кривой. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}
variable {E : IntermediateField k M}
    {π : A7 ≃* (M ≃ₐ[E] M)} {z : E}
variable {δ : Derivation k E E}
variable {W : Submodule k (regularSpace d)}

noncomputable abbrev difference (u v : M →ₐ[k] X) (s : M) (W : Submodule k (regularSpace d)) :=
  (forms d u s - forms d v s).domRestrict W

theorem kernel_le [FiniteDimensional k (regularSpace d)] :
    finrank k (LinearMap.ker (difference u v s W)) ≤ finrank k (common d u v s) := by
  let L : LinearMap.ker (difference u v s W) →ₗ[k] common d u v s :=
    { toFun := fun a => ⟨a.val.val,a.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f:=L)
    (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun x : common d u v s => x.val) he)))

variable [CharZero k] [CharZero M] [IsAlgClosed k]
    (h : CurveField k M) (hc : CurveField k E)
    (ha : Adapted d δ z) (hw : IsCompl (fromBase d E) W)
include h hc ha hw

omit [CharZero k] in
theorem complementary :
    finrank k W + gapGenus k E = gapGenus k M := by
  obtain ⟨_,hg⟩ := h.regular_dimension ha.ne
  rw [← ha.dimension h hc,Submodule.finrank_add_eq_of_isCompl hw.symm,hg]

omit [CharZero k] in
theorem rank_formula (u v : M →ₐ[k] X) :
    finrank k (LinearMap.range (difference u v z.val W)) +
      finrank k (LinearMap.ker (difference u v z.val W)) + gapGenus k E = gapGenus k M := by
  letI := (h.regular_dimension ha.ne).1
  rw [LinearMap.finrank_range_add_finrank_ker]
  exact complementary h hc ha hw

theorem rank_lower [CharZero X] (hn : u ≠ v) (hg : 2 ≤ gapGenus k M) :
    gapGenus k M ≤ finrank k (LinearMap.range (difference u v z.val W)) +
      (gapGenus k M + 1)/2 + gapGenus k E := by
  letI := (h.regular_dimension ha.ne).1
  have he := rank_formula h hc ha hw u v
  have hl := kernel_le (u:=u) (v:=v) (W:=W) (s:=z.val)
  have hu := common_bound h ha.parameter (ha.unit.trans_ne one_ne_zero) hn hg
  omega

end Septic.Monodromy

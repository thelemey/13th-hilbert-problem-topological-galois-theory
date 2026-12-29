import Septic.MonodromyCommon
import Septic.CurveLower

/-! Записка 53. Размерность пространства регулярных форм с коэффициентом из поля частного при согласованном выборе дифференцирований. -/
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

def fromBase (d : Derivation k M M) (E : IntermediateField k M) : Submodule k (regularSpace d) :=
  E.toSubalgebra.toSubmodule.comap (regularSpace d).subtype

theorem mem_fromBase {p : regularSpace d} : p ∈ fromBase d E ↔ p.val ∈ E := Iff.rfl

structure Adapted (d : Derivation k M M) (δ : Derivation k E E) (z : E) : Prop where
  parameter : Transcendental k z.val
  unit : d z.val = 1
  base : δ ≠ 0
  agrees : ∀ a : E, d a.val = (δ a).val

theorem Adapted.ne (h : Adapted d δ z) : d ≠ 0 := by
  intro he
  have hh := h.unit
  rw [he,Derivation.zero_apply] at hh
  exact zero_ne_one hh

variable [CharZero k] [CharZero M] [IsAlgClosed k]
    (h : CurveField k M) (hc : CurveField k E)
include h hc

omit [CharZero M] in
theorem adapted :
    ∃ (d : Derivation k M M) (δ : Derivation k E E) (z : E), Adapted d δ z := by
  obtain ⟨δ,z,hz,he,_⟩ := hc.normalized_forms
  obtain ⟨d,hd⟩ := ConstantCurve.extend_curve_derivation hc h E.val δ
  refine ⟨d,δ,z,?_,?_,?_,hd⟩
  · exact fun hn => hz ((isAlgebraic_algHom_iff E.val E.val.injective).mp hn)
  · change d (E.val z) = 1
    rw [hd,he,map_one]
  · intro hn
    rw [hn,Derivation.zero_apply] at he
    exact zero_ne_one he

omit [CharZero k] in
theorem Adapted.dimension (ha : Adapted d δ z) :
    finrank k (fromBase d E) = gapGenus k E := by
  let L : regularSpace δ →ₗ[k] fromBase d E :=
    { toFun := fun a => ⟨⟨E.val a.val,
        RegularForm.pullback hc h E.val ha.base ha.agrees a.property⟩,a.val.property⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  have hi : Function.Injective L := fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun q : fromBase d E => q.val.val) he))
  have hs : Function.Surjective L := by
    intro b
    let a : E := ⟨b.val.val,b.property⟩
    have hr : RegularForm δ a :=
      reflect_regular (a:=a) hc h ha.base ha.ne ha.agrees b.val.property
    exact ⟨⟨a,hr⟩,rfl⟩
  exact (LinearEquiv.ofBijective L ⟨hi,hs⟩).finrank_eq.symm.trans
    (hc.regular_dimension ha.base).2

end Septic.Monodromy

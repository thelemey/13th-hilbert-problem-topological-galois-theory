import Septic.QuarticMotionClose
import Mathlib.FieldTheory.IntermediateField.Basic

/-! Записка 62. §7. Кольцо выражений с теми же первыми приращениями, что у элементов малого поля. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
open IntermediateField
variable {x' y' : M} {F : IntermediateField k M}

noncomputable def mixRing (V : ValuationSubring M) (c : M) (F : IntermediateField k M) :
    Subring M where
  carrier := {x | ∃ y ∈ F, Close V c x y}
  zero_mem' := ⟨0,F.zero_mem,Close.refl (Reduces.zero V) c⟩
  one_mem' := ⟨1,F.one_mem,Close.refl (Reduces.one V) c⟩
  neg_mem' := by
    rintro a ⟨y,hy,h⟩
    refine ⟨-y,neg_mem hy,?_⟩
    simpa only [zero_sub] using (Close.refl (Reduces.zero V) c).sub h
  add_mem' := by
    rintro a b ⟨x,hx,h⟩ ⟨y,hy,g⟩
    refine ⟨x+y,add_mem hx hy,?_⟩
    simpa only [zero_sub,sub_neg_eq_add] using h.sub ((Close.refl (Reduces.zero V) c).sub g)
  mul_mem' := by
    rintro a b ⟨x,hx,h⟩ ⟨y,hy,g⟩
    exact ⟨x*y,mul_mem hx hy,h.mul g⟩

theorem mix_inv (hx : x ∈ mixRing V c F) (hr : Reduces V x u) (hu : u ≠ 0) :
    x⁻¹ ∈ mixRing V c F := by
  obtain ⟨y,hy,h⟩ := hx
  exact ⟨y⁻¹,inv_mem hy,h.inv hr hu⟩

theorem mix_field (hx : x ∈ F) (hv : x ∈ V) (c : M) : x ∈ mixRing V c F :=
  ⟨x,hx,Close.refl (show Reduces V x (IsLocalRing.residue V ⟨x,hv⟩) from
    ⟨⟨x,hv⟩,rfl,rfl⟩) c⟩

theorem mix_constant (F : IntermediateField k M) (h : OverBase V r)
    (hx : Jet r c x a 0) : x ∈ mixRing V c F :=
  ⟨algebraMap k M a,F.algebraMap_mem a,⟨⟨r a,hx.value,h a⟩,hx.slope⟩⟩

theorem mix_jet (hx : x ∈ mixRing V c F) (hj : Jet r c x a u) :
    ∃ y ∈ F, Jet r c y a u := by
  obtain ⟨y,hy,h⟩ := hx
  exact ⟨y,hy,h.jet hj⟩

end Septic.QuarticMotion

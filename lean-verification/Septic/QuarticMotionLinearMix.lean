import Septic.QuarticMotionFiniteSolve
import Septic.QuarticMotionMixRank

/-! Записка 62. §7. Ранг поля скрытых параметров в аффинно-линейной формуле. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
open IntermediateField
variable {x' y' : M} {F : IntermediateField k M}
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I M} {w h b : I → M}

variable {J : Type} {s : J → M} {p : I → k} {b' : I → Resid V}

theorem mix_finite (hx : x ∈ mixRing V c F) : x ∈ V := by
  obtain ⟨_,_,⟨⟨_,⟨a,rfl,_⟩,_⟩,_⟩⟩ := hx
  exact a.property

theorem affine_entries (hs : ∀ i, s i ∈ mixRing V c F)
    (hA : ∀ i j, RegularMix V F s (A i j)) (hd : Reduces V A.det u) (hu : u ≠ 0)
    (hb : ∀ i, RegularMix V F s (b i)) (hh : ∀ i, h i ∈ F)
    (hw : ∀ i, w i ∈ V) (he : w = A.mulVec h + b) (i : I) :
    w i ∈ mixRing V c F := by
  have ha (l j : I) := (hA l j).mem hs
  have hg (l : I) := (hb l).mem hs
  have hf := solve_finite (fun l j => mix_finite (ha l j)) hd hu hw
    (fun l => mix_finite (hg l)) he
  rw [he,Pi.add_apply]
  exact add_mem (matrix_mem ha (fun j => mix_field (hh j) (hf j) c) i) (hg i)

variable [Algebra k (Resid V)] [CharZero (Resid V)]

theorem affine_rank (hr : OverBase V (algebraMap k (Resid V))) (hs : ∀ i, s i ∈ mixRing V c F)
    (hA : ∀ i j, RegularMix V F s (A i j)) (hd : Reduces V A.det u) (hu : u ≠ 0)
    (hb : ∀ i, RegularMix V F s (b i)) (hh : ∀ i, h i ∈ F)
    (hw : ∀ i, Jet (algebraMap k (Resid V)) c (w i) (p i) (b' i))
    (hl : Big k b') (he : w = A.mulVec h + b) : 2 < Algebra.trdeg k F := by
  have hv (l : I) : w l ∈ V := by
    obtain ⟨a,ha,_⟩ := (hw l).value
    rw [← ha]
    exact a.property
  exact mix_rank hr (affine_entries hs hA hd hu hb hh hv he) hw hl

end Septic.QuarticMotion

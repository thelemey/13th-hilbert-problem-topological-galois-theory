import Septic.PicardFactor
import Septic.FourteenOrbits

/-! Записка 49, §7. Явное разбиение четырнадцати координат на два блока по семь. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F B C N M : Type} [Field F] [Field B] [Field C] [Field N] [Field M]
    [Algebra F B] [Algebra F C] [Algebra F N] [Algebra F M]
open WeierstrassCurve Affine Deformation Density Twist

theorem Factor.reindex {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (e : A ≃+ B) (h : Factor A C) : Factor B C := by
  obtain ⟨d,hd,i,p,he⟩ := h
  refine ⟨d,hd,i.comp e.symm.toAddMonoidHom,e.toAddMonoidHom.comp p,?_⟩
  intro b
  change e (p (i (e.symm b))) = _
  rw [he,map_nsmul,AddEquiv.apply_symm_apply]

abbrev Block (p : F) := Label → (model p).toAffine.Point

noncomputable def splitBlocks (p q : F) :
    ((i : Label ⊕ Label) → (models (model p) (model q) i).toAffine.Point) ≃+
      (Block p × Block q) where
  toFun t := (fun i => t (.inl i),fun i => t (.inr i))
  invFun u := fun i => match i with
    | .inl j => u.1 j
    | .inr j => u.2 j
  left_inv t := by funext i;cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem Factor.blocks {p q : F}
    (h : Factor (Pic0 F B × ((i : Label ⊕ Label) →
      (models (model p) (model q) i).toAffine.Point)) (Pic0 F C)) :
    Factor (Pic0 F B × Block p × Block q) (Pic0 F C) :=
  h.reindex ((AddEquiv.refl _).prodCongr (splitBlocks p q))

end Septic.Pic

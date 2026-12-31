import Septic.CurveIndexArcLiftTail
import Septic.CurveIndexArcTailMoments

/-! Записка 04. §2, лемма 3. Действия на двух блоках из четырёх и трёх меток. -/
namespace Septic.CurveIndex
open PowerSeries Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {q : Fin 4 → F⟦X⟧} {w : Fin 3 → F⟦X⟧} {a : Fin 3 → F}
    {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)} {β : F ≃ₐ[k] F} {t : F}
variable {d : F⟦X⟧} {b : F} {y : Fin 7 → F⟦X⟧} {γ : Equiv.Perm (Fin 7)}

def OnBlocks (γ : Equiv.Perm (Fin 7)) (π : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 3)) : Prop :=
  (∀ i, γ (Fin.castAdd 3 i) = Fin.castAdd 3 (π i)) ∧
  (∀ i, γ (Fin.natAdd 4 i) = Fin.natAdd 4 (τ i))

theorem TailData.blocks [CharZero F] (ha : TailData q a) (hw : LiftsTail q a w)
    (hg : OnBlocks γ π τ) (hq : ∀ i, actSeries t β (q i) = q (π i))
    (hb : ∀ i, β (a i) = a (τ i)) (i : Fin 7) :
    actSeries t β (Fin.append q w i) = Fin.append q w (γ i) := by
  refine Fin.addCases (m:=4) (n:=3) ?_ ?_ i
  · intro j
    rw [hg.1,Fin.append_left,Fin.append_left,hq]
  intro j
  rw [hg.2,Fin.append_right,Fin.append_right,ha.permute hw hq hb]

theorem TailData.moments [CharZero F] (ha : TailData q a) (hw : LiftsTail q a w) :
    arcMoments (Fin.append q w) := by
  letI : CharZero F⟦X⟧ := series_charZero F
  exact arcMoments_of_tail (ha.inj_lift hw) (fun i => (hw i).1)

theorem tail_product (hw : LiftsTail q a w) :
    constantCoeff (-(∏ i, Fin.append q w i)) = -((∏ i, constantCoeff (q i)) * ∏ i, a i) := by
  rw [map_neg,Fin.prod_univ_add (a:=4) (b:=3),map_mul,map_prod,map_prod]
  simp only [Fin.append_left,Fin.append_right,fun i => (hw i).2]

end Septic.CurveIndex

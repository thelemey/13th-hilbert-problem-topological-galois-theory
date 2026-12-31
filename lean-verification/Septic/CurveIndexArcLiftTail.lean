import Septic.CurveIndexArcTailPerm
import Septic.CurveIndexResidueSubstitute

/-! Записка 04. §2, лемма 3. Однозначный подъём трёх оставшихся корней вместе с перестановками. -/
namespace Septic.CurveIndex
open PowerSeries Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {q : Fin 4 → F⟦X⟧} {w : Fin 3 → F⟦X⟧} {a : Fin 3 → F}
    {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)} {β : F ≃ₐ[k] F} {t : F}

structure TailData (q : Fin 4 → F⟦X⟧) (a : Fin 3 → F) : Prop where
  inj : Function.Injective a
  root : ∀ i, tailEquation (constantCoeff ∘ q) (a i) = 0
  simple : ∀ i, auxSlope (headA (constantCoeff ∘ q)) (headB (constantCoeff ∘ q)) (a i) ≠ 0

def LiftsTail (q : Fin 4 → F⟦X⟧) (a : Fin 3 → F) (w : Fin 3 → F⟦X⟧) : Prop :=
  ∀ i, tailEquation q (w i) = 0 ∧ constantCoeff (w i) = a i

theorem TailData.lift (ha : TailData q a) : ∃ w, LiftsTail q a w := by
  obtain ⟨h₁,h₂,h₃⟩ := head_map constantCoeff q
  have hh (i : Fin 3) : ∃ u, tailEquation q u = 0 ∧ constantCoeff u = a i := by
    apply arcCubic_lift
    · rw [h₁,h₂,h₃]
      exact ha.root i
    rw [h₁,h₂]
    exact ha.simple i
  exact Classical.axiomOfChoice hh

theorem TailData.inj_lift (ha : TailData q a) (hw : LiftsTail q a w) :
    Function.Injective w := by
  intro i j h
  exact ha.inj (by rw [← (hw i).2,← (hw j).2,h])

theorem series_charZero (F : Type) [Field F] [CharZero F] : CharZero F⟦X⟧ := by
  constructor
  intro m n e
  have he := congrArg (constantCoeff (R:=F)) e
  simpa only [map_natCast,Nat.cast_inj] using he

theorem TailData.permute [CharZero F] (ha : TailData q a) (hw : LiftsTail q a w)
    (hq : ∀ i, actSeries t β (q i) = q (π i))
    (hb : ∀ i, β (a i) = a (τ i)) (i : Fin 3) :
    actSeries t β (w i) = w (τ i) := by
  letI : CharZero F⟦X⟧ := series_charZero F
  refine arc_unique (A:=headA q) (B:=headB q) (D:=headD q) ?_ (hw (τ i)).1 ?_ ?_
  · change tailEquation q _ = 0
    rw [← tail_permute hq,(hw i).1,map_zero]
  · rw [actSeries_residue,(hw i).2,(hw (τ i)).2,hb]
  · obtain ⟨h₁,h₂,_⟩ := head_map constantCoeff q
    rw [h₁,h₂,(hw (τ i)).2]
    exact ha.simple _

end Septic.CurveIndex

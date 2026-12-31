import Septic.CurveIndexArcComplete
import Septic.CurveIndexArcTetra
import Septic.CurveIndexArcTripleHead
import Septic.CurveIndexArcResidual

/-! Записка 04. §2, лемма 3. Явные дуги для двух пар при заданных остаточных корнях. -/
namespace Septic.CurveIndex
open PowerSeries Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {q : Fin 4 → F⟦X⟧} {w : Fin 3 → F⟦X⟧} {a : Fin 3 → F}
    {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)} {β : F ≃ₐ[k] F} {t : F}
variable {d : F⟦X⟧} {b : F} {y : Fin 7 → F⟦X⟧} {γ : Equiv.Perm (Fin 7)}
open Equiv
variable {R : Type} [CommRing R] {u v z : F} {ω : k}

structure ResidualTriple (v : F) (a : Fin 3 → F) : Prop where
  inj : Function.Injective a
  root : ∀ i, remCubic v (a i) = 0
  simple : ∀ i, auxSlope (headA ![1,1,1,v]) (headB ![1,1,1,v]) (a i) ≠ 0

theorem residual_data (h : constantCoeff ∘ q = ![1,1,1,v]) (ha : ResidualTriple v a) :
    TailData q a := by
  refine ⟨ha.inj,fun i => ?_,fun i => ?_⟩
  · rw [h,residual_eq,ha.root]
  rw [h]
  exact ha.simple i

theorem tetra_arc [CharZero F] (ha : ResidualTriple 1 a)
    (hu : β u = -u) (hv : β v = -v) (hf : ∀ i, β (a i) = a i)
    (hb : b^7 = -(∏ i, a i)) (hn : b ≠ 0) (hh : β b = b) :
    ∃ d y, CompletesArc k (tetraHead u v) a b d y ∧
      (∀ i, actSeries (-1) (1 : F ≃ₐ[k] F) (y i) = y ((liftRot^2).val i)) ∧
      ∀ i, actSeries 1 β (y i) = y (liftFlip.val i) := by
  have he : constantCoeff ∘ tetraHead u v = ![1,1,1,1] := by
    funext i
    rw [Function.comp_apply,tetra_center]
    fin_cases i <;> rfl
  obtain ⟨d,y,h⟩ := (residual_data he ha).complete k hn (by simp [tetra_center,hb])
  exact ⟨d,y,h,h.permute half_blocks (tetra_half k u v) (fun _ => rfl) rfl,
    h.permute flip_blocks (tetra_flip hu hv) hf hh⟩

theorem triple_arc [CharZero F] {e : F} (ha : ResidualTriple v a) (he : e^3 = 1)
    (hs : β e = e) (hu : β u = u) (hv : β v = v) (hf : ∀ i, β (a i) = a (tailCycle i))
    (hb : b^7 = -(v * ∏ i, a i)) (hn : b ≠ 0) (hh : β b = b) :
    ∃ d y, CompletesArc k (tripleHead e u v) a b d y ∧
      (∀ i, actSeries e (1 : F ≃ₐ[k] F) (y i) = y (liftFirst.val i)) ∧
      ∀ i, actSeries 1 β (y i) = y (liftLast.val i) := by
  have hp : ∏ i, constantCoeff (tripleHead e u v i) = v := by
    change ∏ i, (constantCoeff ∘ tripleHead e u v) i = v
    rw [triple_center]
    simp [Fin.prod_univ_succ]
  obtain ⟨d,y,h⟩ := (residual_data (triple_center e u v) ha).complete k hn (by rw [hp,hb])
  exact ⟨d,y,h,h.permute first_blocks (triple_first k he u v) (fun _ => rfl) rfl,
    h.permute last_blocks (triple_last hs hu hv) hf hh⟩

end Septic.CurveIndex

import Septic.CurveIndexArcBlocks
import Septic.CurveIndexArcNormalize

/-! Записка 04. §2, лемма 3. Одновременное дополнение четырёх рядов с сохранением всех заданных симметрий. -/
namespace Septic.CurveIndex
open PowerSeries Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {q : Fin 4 → F⟦X⟧} {w : Fin 3 → F⟦X⟧} {a : Fin 3 → F}
    {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)} {β : F ≃ₐ[k] F} {t : F}
variable {d : F⟦X⟧} {b : F} {y : Fin 7 → F⟦X⟧} {γ : Equiv.Perm (Fin 7)}

structure CompletesArc (k : Type) [Field k] [Algebra k F] (q : Fin 4 → F⟦X⟧)
    (a : Fin 3 → F) (b : F) (d : F⟦X⟧) (y : Fin 7 → F⟦X⟧) : Prop where
  center : constantCoeff d = b
  first : ∀ i : Fin 4, d * y (Fin.castAdd 3 i) = q i
  moments : arcMoments y
  prod : ∏ i, y i = -1
  permute : ∀ {γ π τ} {t : F} {β : F ≃ₐ[k] F}, OnBlocks γ π τ →
      (∀ i, actSeries t β (q i) = q (π i)) → (∀ i, β (a i) = a (τ i)) → β b = b →
      ∀ i, actSeries t β (y i) = y (γ i)

theorem TailData.complete (k : Type) [Field k] [Algebra k F] [CharZero F]
    (ha : TailData q a) (hn : b ≠ 0)
    (hb : b^7 = -((∏ i, constantCoeff (q i)) * ∏ i, a i)) :
    ∃ d y, CompletesArc k q a b d y := by
  obtain ⟨w,hw⟩ := ha.lift
  obtain ⟨d,hd,he⟩ := seventh_lift (hb.trans (tail_product hw).symm) hn
  have hh : constantCoeff d ≠ 0 := he.symm ▸ hn
  refine ⟨d,arcScale d (Fin.append q w),he,?_,arcScale_moments (ha.moments hw),
    arcScale_prod hh hd,?_⟩
  · intro i
    rw [arcScale_eq hh,Fin.append_left]
  intro γ π τ t β hg hq hu hv
  exact arcScale_permute hh hd (by rw [he,hv]) (ha.blocks hw hg hq hu)

end Septic.CurveIndex

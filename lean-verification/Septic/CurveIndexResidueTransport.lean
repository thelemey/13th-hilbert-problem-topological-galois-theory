import Septic.CurveIndexResidueSeries
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! Записка 04. §2, лемма 3. Проверка стабилизатора места на образующих поля. -/
namespace Septic.CurveIndex
open PowerSeries
open scoped Classical
variable {k E F L : Type} [Field k] [Field E] [Field F] [Field L] [Algebra k E] [Algebra k F]
    [Algebra F⟦X⟧ L] [IsFractionRing F⟦X⟧ L]
    {j : E →+* L} {s : E ≃ₐ[k] E} {β : F ≃ₐ[k] F}
variable {I : Type} {x : I → E} {w : I → F⟦X⟧} {π : I → I}
    {φ : F⟦X⟧ →+* F⟦X⟧}

theorem seriesPlace_over
    (hj : ∀ a : k, j (algebraMap k E a) = algebraMap F⟦X⟧ L (C (algebraMap k F a)))
    (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (hw : ∀ i, j (x i) = algebraMap F⟦X⟧ L (w i))
    (hs : ∀ i, s (x i) = x (π i))
    (hi : Function.Injective φ) (hc : ∀ a : k, φ (C (algebraMap k F a)) = C (algebraMap k F a))
    (he : ∀ i, φ (w i) = w (π i)) (hr : ∀ f, constantCoeff (φ f) = β (constantCoeff f)) :
    (seriesPlace j hj).over s β := by
  let ψ := (algebraMap F⟦X⟧ L).comp φ
  have hψ : Function.Injective ψ := (IsFractionRing.injective F⟦X⟧ L).comp hi
  let τ : L →+* L := IsFractionRing.lift hψ
  have ht (w) : τ (algebraMap F⟦X⟧ L w) = algebraMap F⟦X⟧ L (φ w) :=
    IsFractionRing.lift_algebraMap hψ w
  have hu (b : E) : j (s b) = τ (j b) := by
    have hm : b ∈ IntermediateField.adjoin k (Set.range x) := hx.symm ▸ (show b ∈
      (⊤ : IntermediateField k E) from True.intro)
    induction hm using IntermediateField.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      rw [hs,hw,hw,ht,he]
    | algebraMap a => rw [s.commutes,hj,ht,hc]
    | add a b _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | inv a _ ha => rw [map_inv₀,map_inv₀,ha,map_inv₀,map_inv₀]
    | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb,map_mul,map_mul]
  rintro a _ ⟨f,hf,rfl⟩
  exact ⟨φ f,by rw [hu,hf,ht],hr f⟩

end Septic.CurveIndex

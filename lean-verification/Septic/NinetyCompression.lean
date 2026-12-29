import Septic.NinetyImageAction
import Septic.NinetyImageModel
import Septic.NinetySevenOver
import Septic.NinetyEmbedded

/-! Записка 52. Сжатие степени 90 в исходном надполе в смысле записки 50. -/
namespace Septic.Ninety
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x : Label → Ω} {a b c : Ω}

def Attained (L : IntermediateField K Ω) (x : Label → Ω) : Prop :=
  ∃ (E : IntermediateField k Ω) (w : Label → Ω) (l : k) (s : labelField k w),
    Compression L E (labelField k w) ∧ extensionDegree K E = 90 ∧
    PairedAction E x w ∧ Model l s (labelIn k w) ∧ gapGenus k (labelField k w) = 136

set_option maxHeartbeats 600000 in
theorem Step.compression [IsGalois K L] {α : A7 ≃* (L ≃ₐ[K] L)}
    (h : Step k α) {X : Label → L} (hp : PermutesSeven α X)
    (hX : ∀ i, (X i).val = x i) (hi : Function.Injective x) : Attained L x := by
  obtain ⟨N,_,_,_,_,_,_,_,_,j,R,π,l,w,s,hd,hm,hg,hπ,hw,m,_⟩ := h.embedded Ω
  let E := imageBase R j
  let z := j ∘ w
  have ha : PairedAction E x z := image_action j α π hX hp hπ hw
  obtain ⟨hz,t,ht⟩ := image_model ((j.restrictScalars K).restrictScalars k) m ha
  have hl : labelField k z ≤ E ⊔ L.restrictScalars k := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact image_inside j hg (w i)
  obtain ⟨he,hdeg⟩ := image_degree R j
  have hd' : extensionDegree K E = 90 := hdeg.trans hd
  have hmeet := image_meet j hm
  have hs : SevenOver E (labelField k z) := seven_labels α X hp hX hi hz ha he hmeet hl
  refine ⟨E,z,l,t,?_,hd',ha,ht,ht.genus⟩
  exact ⟨he,by rw [hd']; decide,hmeet,ht.properties.1,hl,hs⟩

end Septic.Ninety

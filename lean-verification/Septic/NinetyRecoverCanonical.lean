import Septic.NinetyRecoverDescent
import Septic.NinetyCompression

/-! Записка 52. §8. В исходной реализации степени 90 семь меток порождают весь композит над L. -/
namespace Septic.Ninety
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x : Label → Ω} {a b c : Ω}

set_option maxHeartbeats 600000 in
theorem WithRecovery.compression [IsGalois K L] {α : A7 ≃* (L ≃ₐ[K] L)}
    {q : K} {l : k} (h : WithRecovery K q l α) {X : Label → L} (hp : PermutesSeven α X)
    (hX : ∀ i, (X i).val = x i) (hi : Function.Injective x) :
    ∃ (E : IntermediateField k Ω) (w : Label → Ω) (t : labelField k w),
      Compression L E (labelField k w) ∧ extensionDegree K E = 90 ∧
      PairedAction E x w ∧ Model l t (labelIn k w) ∧ gapGenus k (labelField k w) = 136 ∧
      E ⊔ L.restrictScalars k = L.restrictScalars k ⊔ labelField k w := by
  obtain ⟨N,_,_,_,_,_,_,_,_,j,R,π,w,s,hd,_,hm,hg,hπ,hw,m,hgen,_,_⟩ := h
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
  let Y := L.restrictScalars k ⊔ labelField k z
  have heY : E ≤ Y := by
    rintro a ⟨b,_,hba⟩
    change j b = a at hba
    rw [← hba]
    refine generated_mem j.toRingHom Y hgen ?_ ?_ b
    · intro a
      change j (algebraMap L N a) ∈ Y
      rw [j.commutes]
      exact (show L.restrictScalars k ≤ Y from le_sup_left) a.property
    · rintro _ ⟨a,rfl⟩
      exact (show labelField k z ≤ Y from le_sup_right)
        (subset_adjoin k _ (Set.mem_range_self (f:=z) a))
  refine ⟨E,z,t,?_,hd',ha,ht,ht.genus,le_antisymm
    (sup_le heY le_sup_left) (sup_le le_sup_right hl)⟩
  exact ⟨he,by rw [hd']; decide,hmeet,ht.properties.1,hl,hs⟩

end Septic.Ninety

import Septic.HasseSpecialization
import Septic.HasseLiftCover
import Septic.HasseEvenTest
import Septic.HasseOrdinary

/-! Записка 55. §7. Из геометрических условий на одно место вытекают оба утверждения (1) в характеристике нуль. -/
namespace Septic.HasseWitt
open IntermediateField Polynomial Module Equiv
open scoped Classical IntermediateField
variable {K M : Type} [Field K] [Field M] [Algebra K M]
    {a b c : K} {x : Label → M}
    (hx : RootLabels (algebraMap K M a) (algebraMap K M b) (algebraMap K M c) x)
    (hg : adjoin K (Set.range x) = ⊤)

include hx hg in
theorem Specializes.test [CharZero K] {l : K} (h : Specializes M a b c l) :
    ∃ σ : Perm Label ≃* (M ≃ₐ[K] M), (∀ g i, σ g (x i) = x (g i)) ∧
      OneRootTest (evenField σ) x (algebraMap K M l) := by
  obtain ⟨V,k,_,_,_,_,t,ht,hl,ha,hb,hc,hbase,hlift⟩ := h
  letI := residue_characteristic (V:=V) k
  letI := (generic_galois hx hg).1
  obtain ⟨_,_,z,σ,τ,m,_,hσ,hτ,he⟩ := lift_cover hx hg ht ha hb hc hbase hlift
  exact ⟨σ,hσ,even_test σ hσ (evenAction (fullAction τ)) (fun g => he g.val)
    hx.inj hl m.properties.1 (m.vanishes τ hτ)⟩

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CharZero Ω]
    {U D : IntermediateField k Ω} {z : Label → Ω} {l : k} {A B C : U}

theorem Specializes.conclusion
    (h : Specializes (labelField U z) A B C (algebraMap k U l))
    (hr : RootLabels A.val B.val C.val z) (hd : D ≤ U) :
    Conclusion A.val B.val C.val z (orientedBase k A.val B.val C.val z ⊔ D)
      (algebraMap k Ω l) := by
  have hc : coeffField k A.val B.val C.val ≤ U := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact A.property
    · exact B.property
    · exact C.property
  have hy : RootLabels (algebraMap U Ω A) (algebraMap U Ω B) (algebraMap U Ω C) z := hr
  obtain ⟨σ,hσ,ht⟩ := h.test hy.lift_K (labelIn_generate U z)
  exact from_even_field σ hσ hr hc hd ht

end Septic.HasseWitt

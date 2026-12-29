import Septic.WildStageAction
import Septic.WildEnlargedTest

/-! Записка 56. §6. Следствие условия P на каждом достижимом этапе. Существование места остаётся гипотезой. -/
namespace Septic.Wild
open IntermediateField HasseWitt Frobenius
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {B E : IntermediateField K Ω} {r : K} {x : Label → Ω} {a b c : Ω}

theorem Property.conclusion [CharZero Ω] [IsAlgClosed Ω] (h : Property E x r)
    (hx : RootLabels a b c x) (hl : orientedBase K a b c x ≤ E) :
    Conclusion a b c x E (algebraMap K Ω ((3+2*r)/9)) := by
  let L := labelField E x
  obtain ⟨_,_,_,hr⟩ := over_coeff hx ((coeff_le_oriented K a b c x).trans hl)
  obtain ⟨_,hg⟩ := label_galois hr
  obtain ⟨π,hπ,he⟩ := h
  have hc := descend_conclusion L.val.toRingHom π hπ (fun _ => rfl)
    (fun z hz => ⟨⟨z,hz⟩,rfl⟩) hx hl (he.test hπ hr.lift_K.inj)
  have heq : L.val.toRingHom (algebraMap E L ((3+2*algebraMap K E r)/9)) =
      algebraMap K Ω ((3+2*r)/9) := by
    rw [map_div₀ (algebraMap K Ω),map_add,map_mul,map_ofNat,map_ofNat,map_ofNat]
    rfl
  rwa [heq] at hc

theorem conditional_obstruction [CharZero Ω] [IsAlgClosed Ω] [Algebra ℂ Ω] {s : ℂ}
    (hs : s^2 = 21) (hi : AlgebraicIndependent ℂ ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg ℂ Ω = 3)
    (hp : ∀ F, FullStage (septicField ℂ a b c x) F → Property F x s) :
    ¬ SolvableByTower (orientedBase ℂ a b c x) (septicField ℂ a b c x) := by
  rw [Ninety.complex_criterion (Ninety.choose_parameter hs) hi hx ht 0]
  rintro ⟨F,t,hf,w,hw,hn,he⟩
  exact hn (((hp F ⟨t,hf⟩).conclusion hx t.le).2 0 w hw he)

end Septic.Wild

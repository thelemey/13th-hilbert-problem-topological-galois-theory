import Septic.WildReady
import Septic.HasseSpecializationTest
import Septic.HasseRamification

/-! Записка 56. §4. Начало индукции на поле упорядоченных корней. Проверка простоты полюсов наверху. -/
namespace Septic.Wild
open Finset Module IntermediateField HasseWitt Frobenius
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero Ω]
    {U D : IntermediateField K Ω} {x : Label → Ω} {l : K} {A B C : U}
    {S : Set Ω}

theorem initial_poles {k M : Type} [Field k] [Field M] [Algebra k M] [CharP k 17]
    [IsAlgClosed k] {t : M} {z : Label → M} (m : Cover k t z) : SimplePoles k t := by
  letI := charP_of_injective_algebraMap' k M 17
  exact ⟨pole_exists m.properties.1 m.trans,fun v hv hp =>
    (m.infinite (w:=(⟨v,hv⟩ : Pic.Place k M)) hp).2.1⟩

set_option maxHeartbeats 650000 in
theorem initial {V : ValuationSubring (labelField U x)} {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k (Resid V)] [CharP (Resid V) 17] {t : Resid V}
    (ht : Transcendental k t)
    (hl : Reduces V (algebraMap U (labelField U x) (algebraMap K U l)) 14)
    (ha : Reduces V (algebraMap U (labelField U x) A) t)
    (hb : Reduces V (algebraMap U (labelField U x) B) t)
    (hc : Reduces V (algebraMap U (labelField U x) C) (t^6))
    (hbase : BaseResidue U k⟮t⟯ V) (hlift : BaseLifts U k⟮t⟯ V)
    (hr : RootLabels A.val B.val C.val x) (hd : D ≤ U)
    (hs : ∀ d ∈ S, ∃ (w : U) (v : k), w.val = d ∧
      Reduces V (algebraMap U (labelField U x) w) (algebraMap k (Resid V) v)) :
    Ready (orientedBase K A.val B.val C.val x ⊔ D) x (algebraMap K Ω l) S A.val := by
  have hp : coeffField K A.val B.val C.val ≤ U := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact A.property
    · exact B.property
    · exact C.property
  have hy : RootLabels (algebraMap U Ω A) (algebraMap U Ω B) (algebraMap U Ω C) x := hr
  letI := residue_characteristic (V:=V) k
  letI := (generic_galois hy.lift_K (labelIn_generate U x)).1
  obtain ⟨_,_,z,σ,τ,m,_,hσ,hτ,he⟩ :=
    lift_cover hy.lift_K (labelIn_generate U x) ht ha hb hc hbase hlift
  refine ⟨U,labelField U x,inferInstance,inferInstance,inferInstance,inferInstance,
    (labelField U x).val.toRingHom,V,k,inferInstance,inferInstance,inferInstance,inferInstance,
    alternatingAction σ,evenAction (fullAction τ),labelIn U x,_,_,t,
    ⟨m.properties.1,m.vanishes τ hτ,fun g => he g.val⟩,
    lift_oriented σ hσ hp hd,fun _ => rfl,fun g => hσ g.val,rfl,hl,rfl,ha,initial_poles m,?_⟩
  intro d h
  obtain ⟨w,v,hv,hw⟩ := hs _ h
  exact ⟨algebraMap U (labelField U x) w,v,hv,hw⟩

end Septic.Wild

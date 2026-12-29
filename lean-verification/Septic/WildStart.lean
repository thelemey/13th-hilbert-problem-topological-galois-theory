import Septic.WildInitial
import Septic.WildTower
import Septic.HasseRestrictBase

/-! Записка 56. §4. Ограничение начальной специализации с сохранением всех целых сдвигов из D. -/
namespace Septic.Wild
open Finset Module IntermediateField HasseWitt Frobenius
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero Ω]
    {U D : IntermediateField K Ω} {x : Label → Ω} {l : K} {A B C : U}
    {S : Set Ω}
variable {W : ValuationSubring Ω} {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k (Resid W)] [CharP (Resid W) 17] {t : Resid W} {a b c : Ω}

def Starts (D : IntermediateField K Ω) (W : ValuationSubring Ω)
    (a b c : Ω) (x : Label → Ω) (l : K) : Prop :=
  Ready (orientedBase K a b c x ⊔ D) x (algebraMap K Ω l) {d | d ∈ D ∧ d ∈ W} a

set_option maxHeartbeats 600000 in
theorem start_of_place (ht : Transcendental k t)
    (hl : Reduces W (algebraMap K Ω l) 14)
    (ha : Reduces W A.val t) (hb : Reduces W B.val t) (hc : Reduces W C.val (t^6))
    (hbase : BaseResidue U k⟮t⟯ W) (hlift : BaseLifts U k⟮t⟯ W)
    (hr : RootLabels A.val B.val C.val x) (hd : D ≤ U)
    (hs : ∀ d ∈ D, d ∈ W → ∃ v : k, Reduces W d (algebraMap k (Resid W) v)) :
    Starts D W A.val B.val C.val x l := by
  let L := labelField U x
  obtain ⟨V,j,hj⟩ := restrict_place L W
  obtain ⟨f,hf⟩ := hj.lift_constants hlift
  letI := f.toAlgebra
  have hp : CharP (Resid V) 17 := by
    letI := j.toAlgebra
    exact residue_characteristic (V:=W) (Resid V)
  obtain ⟨s,hA,he⟩ := hj.preimage (x:=algebraMap U L A) ha
  obtain ⟨ht',hbase',hlift'⟩ := hj.restrict_base hf he ht hbase hlift
  refine initial (V:=V) (A:=A) (B:=B) (C:=C) (l:=l) ht' ?_ hA ?_ ?_ hbase' hlift' hr hd ?_
  · apply hj.descend
    rw [map_ofNat]
    exact hl
  · apply hj.descend
    rw [he]
    exact hb
  · apply hj.descend
    rw [map_pow,he]
    exact hc
  rintro d ⟨hD,hW⟩
  obtain ⟨v,hv⟩ := hs d hD hW
  refine ⟨⟨d,hd hD⟩,v,rfl,hj.descend ?_⟩
  rw [show j (algebraMap k (Resid V) v) = algebraMap k (Resid W) v from hf v]
  exact hv

omit [CharZero Ω] [CharP (Resid W) 17] in
theorem constants {F : IntermediateField K Ω} (hd : D ≤ F) :
    ∀ d ∈ D, d ∈ W → ∃ v : residueOf F W, Reduces W d (algebraMap (residueOf F W) (Resid W) v) := by
  intro d hD hW
  let w : W := ⟨d,hW⟩
  let v := IsLocalRing.residue W w
  have he : Reduces W d v := ⟨w,rfl,rfl⟩
  exact ⟨⟨v,⟨⟨d,hd hD⟩,he⟩⟩,he⟩

end Septic.Wild

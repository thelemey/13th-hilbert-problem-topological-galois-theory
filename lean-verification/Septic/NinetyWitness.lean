import Septic.NinetyChain
import Septic.NinetyNormalize

/-! Записка 52. От выбранного поля кривой к нормированной семёрке и нулю с контролем поля двойных отношений. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x w t : Label → Ω} {a b c l₀ p q r : Ω} {l : k}

def Witness (L : IntermediateField K Ω) (E : IntermediateField k Ω) (x w : Label → Ω)
    (t : Label → Ω) (B : Quarter.Frame Ω) : Prop :=
  Solution L x t B ∧ crossField k t ≤ labelField k w ∧
    ∃ (P : Polynomial k) (F : IntermediateField k Ω), P.natDegree ≤ 13 ∧
      Selected k x (polynomialLabels P w) ∧ ProjectivePair (polynomialLabels P w) t ∧
      FullStage (stageField L E) F ∧ coordinates K (entries B) ≤ F

omit [CharZero k] [CharZero Ω] [IsAlgClosed k] [IsAlgClosed Ω] in
theorem inter_aux (he : K ≤ E) (hm : E ⊓ L.restrictScalars k = K)
    (hf : FullStage (stageField L E) F) : F ⊓ L.restrictScalars k = K := by
  apply le_antisymm _ (le_inf (he.trans hf.tower.le) (base_le L))
  intro a ha
  have hh : a ∈ F ⊓ (stageField L E).restrictScalars k :=
    ⟨ha.1,subset_adjoin E (L : Set Ω) ha.2⟩
  exact hm.le ⟨hf.inter.le hh,ha.2⟩

set_option maxHeartbeats 650000 in
theorem witness [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L)
    (hp : PermutesSeven ρ X) (hX : L.val ∘ X = x) (hi : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (hk : coeffField k a b c ≤ K)
    (hr : crossRank k x = 3) (ht : Algebra.trdeg k Ω = 3) (hK : Algebra.trdeg k K = 3)
    (hc : Compression L E (labelField k w)) (ha : PairedAction E x w) (hw : Function.Injective w) :
    ∃ (t : Label → Ω) (B : Quarter.Frame Ω), Witness L E x w t B := by
  subst x
  let T := stageField L E
  let U := stageValue L E ∘ X
  letI : IsGalois E T := stage_galois L hc.base
  obtain ⟨π,hπ⟩ := stage_action ρ X hp hc.base hc.full
  have he : Algebra.trdeg k E = 3 := le_antisymm
    ((trdeg_le_of_injective E.val E.val.injective).trans ht.le)
    (hK.ge.trans (trdeg_le_of_injective (inclusion hc.base) (inclusion hc.base).injective))
  letI := algebraic_after_three he ht
  letI : IsAlgClosure E Ω := ⟨inferInstance,inferInstance⟩
  letI : IsGalois E Ω := ⟨⟩
  have hl : labelField k w ≤ T.restrictScalars k := by
    rw [show T = stageField L E from rfl,stageField_eq]
    exact hc.inside
  obtain ⟨P,Y,hP,hY,hy,_,hr',hs⟩ := select_diagram π (X:=U) hπ hx hi ht he
    (hk.trans hc.base) ha hl hw hc.curve.trdeg
  have hu : Function.Injective U := fun _ _ h => hx.inj (congrArg T.val h)
  obtain ⟨F,t,hf,hp',hn,hh⟩ := normalize π (X:=U) hπ hu hy hs hr'
  obtain ⟨B,hb,hb'⟩ := solution ρ X hp (fun _ => rfl) hx hk hr ht hK
    (hc.base.trans hf.tower.le) (inter_aux hc.base hc.full hf) hp' hn
  rw [hY] at hs hh
  refine ⟨t,B,hb',?_,P,F,hP,hs,hh,hf,hb⟩
  unfold crossField
  rw [hh.normalized_eq]
  refine (crossField_le k _).trans (adjoin_le_iff.mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact polynomialLabels_mem (fun j => subset_adjoin k _ (Set.mem_range_self j)) P i

end Septic.Ninety

import Septic.SepticPencil
import Septic.RankThreeArrows
import Septic.GeometricAction

/-! Записка 47. Септика и три пары квадратичных дробей.
Формулы j и μ рассматриваются как функции коэффициентов квартики. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

def ThreeArrows (k : Type) [Field k] [Algebra k Ω] (x t : Label → Ω) : Prop :=
  ∃ (U W : Form Ω) (z : Row Ω),
    RegularPencil x t U W z ∧
    (∀ i, ∃ p q, RankThreeArrows k x t (member U W (z i)) p q) ∧
    IsTranscendenceBasis k (familyJ U W z) ∧ wedge k (familyJ U W z) ≠ 0 ∧
    ∀ i l n, i ≠ l →
      AlgebraicIndependent k ![familyJ U W z i,familyJ U W z l,familyMu U W z n]

theorem Prepared.three_arrows {D : IntermediateField k Ω} {t : Label → Ω}
    {U W : Form Ω} {z : Row Ω} (h : Prepared D x t U W z)
    (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k Ω = 3)
    (ht : ∀ i, t i ∈ D) (hi : Function.Injective t) (r : Realizes k t) :
    ThreeArrows k x t := by
  obtain ⟨_,hj⟩ := h.full
  refine ⟨U,W,z,h.regular,?_,hj.independent.isTranscendenceBasis_of_trdeg_le_of_finite
    (by simp [hm]),(wedge_ne_iff_independent _ _).mpr hj.independent,hj.marked⟩
  intro i
  obtain ⟨p,q,_,ha⟩ := (h.regular.diagram i).arrows (h.relative.s i) hd hm ht hi r
  exact ⟨p,q,ha⟩

set_option maxHeartbeats 600000 in
theorem septic_three_arrows (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (t : Label → stageField L E),
        PermutesSeven π (stageValue L E ∘ labelIn K x) ∧ PermutesSeven π t ∧
        Function.Injective t ∧ crossRank k t = 1 ∧ ThreeArrows k x ((stageField L E).val ∘ t) := by
  intro K L
  constructor
  · intro h
    obtain ⟨E,s,π,D,t,hπ,hd,_,_,hp,hin,hm,hr,U,W,z,hz⟩ := (septic_pencil hi hx ht).mp h
    let j := (stageField L E).val.restrictScalars k
    have he := (D.equivMap j).trdeg_eq.symm.trans hd
    have hh : Prepared (D.map j) x (j ∘ t) U W z := hz
    exact ⟨E,s,π,t,hπ,hp,hin,hr,Prepared.three_arrows hh he ht
      (fun i => ⟨_,hm i,rfl⟩) (j.injective.comp hin) (ambient_realizes j (realizes_constants π hp))⟩
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,_⟩
    obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
    have hj : Function.Injective (labelIn K x) := fun _ _ he => hx.inj (congrArg L.val he)
    exact (tower_iff_rank_one ρ _ hρ hj (oriented_fg k a b c x)
      (oriented_trdeg hi ht x)).mpr ⟨E,s,π,t,hπ,hp,hin,hr⟩

end Septic

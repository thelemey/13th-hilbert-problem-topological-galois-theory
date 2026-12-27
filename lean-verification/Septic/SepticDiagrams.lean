import Septic.DiagramField
import Septic.SepticLabels

/-! Записка 47. Критерий через три диаграммы, включая род поля
функций каждой кривой и разрешимую разметку над полем этапа. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x t : Label → Ω}

omit [CharZero Ω] [IsAlgClosed Ω] in
theorem Diagram.Scaled.general_point {A B : Form Ω} (h : Scaled A B)
    {M : Type} [Field M] [Algebra Ω M] (u v : M) :
    GeneralPoint A u v ↔ GeneralPoint B u v := by
  obtain ⟨s,hs,he⟩ := h
  have hn := (map_ne_zero_iff _ (algebraMap Ω M).injective).mpr hs
  have hh : atPair (mapForm (algebraMap Ω M) A) u v =
      algebraMap Ω M s * atPair (mapForm (algebraMap Ω M) B) u v := by
    simp [atPair,specialize,quad,transpose,mapForm,he]
    ring
  simp only [GeneralPoint,hh,mul_eq_zero,hn,false_or]

omit [CharZero Ω] [IsAlgClosed Ω] in
set_option maxHeartbeats 800000 in
theorem Diagram.Scaled.genus {A B : Form Ω} (h : Scaled A B) (hg : HasGenusOne B) :
    HasGenusOne A := by
  obtain ⟨⟨M,f,g,u,v,he⟩,hp⟩ := hg
  exact ⟨⟨M,f,g,u,v,(h.general_point u v).mpr he⟩,
    fun N _ _ r s hr => hp N r s ((h.general_point r s).mp hr)⟩

omit [CharZero k] [IsAlgClosed k] in
theorem ThreeDiagrams.genus (h : ThreeDiagrams k x t) (B : Presentation Ω)
    (hb : B.Through x t) : HasGenusOne B.matrix := by
  obtain ⟨U,W,z,_,_,_,hz,_⟩ := h
  obtain ⟨i,hi,_⟩ := hz.complete hb.nonzero B.determinant_zero hb.points
  exact hi.genus (has_genus_one (hz.denominators i).1)

theorem septic_diagrams (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (t : Label → stageField L E),
        PermutesSeven π (stageValue L E ∘ labelIn K x) ∧ PermutesSeven π t ∧
        Function.Injective t ∧ crossRank k t = 1 ∧
        let w := (stageField L E).val ∘ t
        ThreeDiagrams k x w ∧ LabelsOver L E x w ∧
        ∀ B : Presentation Ω, B.Through x w → HasGenusOne B.matrix := by
  intro K L
  refine Iff.trans (septic_labels hi hx ht) ?_
  constructor
  · rintro ⟨E,s,π,u,hπ,hp,hin,hr,ha,hl⟩
    exact ⟨E,s,π,u,hπ,hp,hin,hr,ha,hl,ha.genus⟩
  · rintro ⟨E,s,π,u,hπ,hp,hin,hr,ha,hl,_⟩
    exact ⟨E,s,π,u,hπ,hp,hin,hr,ha,hl⟩

end Septic

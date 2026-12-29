import Septic.CommonFiber
import Septic.SepticBaseGenus

/-! Записка 49, теорема 2. Обе оценки для самих геометрических
слоёв одной подготовки степени не выше 48. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

set_option maxHeartbeats 950000 in
theorem septic_fiber_genus (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (t : Label → stageField L E),
        PermutesSeven π (stageValue L E ∘ labelIn K x) ∧ PermutesSeven π t ∧
        Function.Injective t ∧ crossRank k t = 1 ∧
        SimpleHessian ((stageField L E).val ∘ t) ∧
        ∃ (D : IntermediateField k Ω) (U W : Form Ω) (z : Row Ω),
          D.FG ∧ Algebra.trdeg k D = 1 ∧ (∀ i, (t i : Ω) ∈ D) ∧
          ∃ h : Prepared D x ((stageField L E).val ∘ t) U W z, MovingSums k h.regular hx ∧
            IndependentMarks k h.regular hx ∧ CommonFiber L E D h.regular hx := by
  intro K L
  let y := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hj : Function.Injective y := fun _ _ he => hx.inj (congrArg L.val he)
  constructor
  · intro H
    obtain ⟨E,s,π,D,t,hπ,hd,_,_,⟨hp,hin,hm,hr,U,W,z,hz⟩,hs⟩ :=
      (septic_simple_pencil hi hx ht).mp H
    let M := stageField L E
    letI := stage_galois L s.tower.le
    letI := oriented_stage_galois hi ht s.tower.le
    letI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let j := M.val.restrictScalars k
    have hc : ConjugatePairs E x (M.val ∘ t) := conjugate_pairs π hπ hp
    have h : Prepared (D.map j) x (M.val ∘ t) U W z := hz
    letI := Finite.of_equiv A7 π.toEquiv
    letI := IsGalois.finiteDimensional_of_finite E M
    have hfg : (D.map j).FG := by
      have hh := subfield_fg (finite_stage_fg M (s.tower.fg (oriented_fg k a b c x))) D
      obtain ⟨S,hS,rfl⟩ := fg_def.mp hh
      rw [adjoin_map]
      exact fg_adjoin_of_finite (hS.image j)
    have hD := (D.equivMap j).trdeg_eq.symm.trans hd
    have hmem (i) : (t i : Ω) ∈ D.map j := ⟨_,hm i,rfl⟩
    have hn : crossRank k (j ∘ t) ≠ 0 := by rw [crossRank_map,hr]; exact one_ne_zero
    have hind := h.independent_marks hi hx ht hs (Or.inl ⟨hmem,hn⟩) hc ρ y hρ rfl s
    have ho := h.full_orbits hx ht hc ρ y hρ rfl s hind
    have hb := h.base_estimates hx ⟨top_fg hfg,hD⟩ (h.pair_estimates hx ht hD hfg ho)
    have hl : D.map j ≤ M.restrictScalars k := by
      rintro _ ⟨u,_,rfl⟩
      exact u.property
    have hu (i) : x i ∈ M := (stageValue L E (y i)).property
    exact ⟨E,s,π,t,hπ,hp,hin,hr,hs,D.map j,U,W,z,hfg,hD,hmem,h,h.all_sums hi hx hc ρ y hρ rfl s,
      hind,h.common_fiber ρ y hρ s hx hc (oriented_fg k a b c x) hu (fun i => (t i).property) hl hb⟩
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,_⟩
    exact (tower_iff_rank_one ρ y hρ hj (oriented_fg k a b c x)
      (oriented_trdeg hi ht x)).mpr ⟨E,s,π,t,hπ,hp,hin,hr⟩

end Septic

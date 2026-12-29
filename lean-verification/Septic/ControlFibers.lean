import Septic.SepticFiberGenus

/-! Записка 49, предложение 3. Все три геометрических слоя на
одной общей подготовке в контрольном примере при E = K. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

namespace Control
open scoped IntermediateField

theorem septic_control_fibers (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    ∃ P : Polynomial k, P.natDegree ≤ 13 ∧
      let t := polynomialLabels P x
      ConjugatePairs (orientedBase k a b c x) x t ∧ Function.Injective t ∧
      crossRank k t = 3 ∧ SimpleHessian t ∧
        ∃ (U W : Form Ω) (z : Row Ω) (h : Prepared k⟮a⟯ x t U W z),
          AlgebraicIndependent k (familyJ U W z) ∧ MovingSums k h.regular hx ∧
            IndependentMarks k h.regular hx ∧ Arrows k x t U W z ∧ CommonFiber (septicField k a b c x) (orientedBase k a b c x) k⟮a⟯ h.regular hx := by
  obtain ⟨P,hP,hc,hin,hr,hs,U,W,z,h,hj,hu,hv,ha,ho⟩ := septic_control_orbits hi hx ht
  refine ⟨P,hP,hc,hin,hr,hs,U,W,z,h,hj,hu,hv,ha,?_⟩
  let K := orientedBase k a b c x
  let L := septicField k a b c x
  let M := stageField L K
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  letI := oriented_stage_galois (x := x) hi ht le_rfl
  have he : FullStage L K := ⟨.refl,inf_eq_left.mpr (base_le L)⟩
  have hd : Algebra.trdeg k k⟮a⟯ = 1 := trdeg_singleton (show Transcendental k a from hi.transcendental 0)
  have hfg : k⟮a⟯.FG := fg_adjoin_of_finite (Set.finite_singleton _)
  have hb := h.base_estimates hx ⟨top_fg hfg,hd⟩ (h.pair_estimates hx ht hd hfg ho)
  have h₀ (i) : x i ∈ M := (stageValue L K (labelIn K x i)).property
  have h₁ : k⟮a⟯ ≤ M.restrictScalars k := by
    apply adjoin_simple_le_iff.mpr
    have hh : a ∈ K := coeff_le_oriented k a b c x (subset_adjoin k _ ⟨0,rfl⟩)
    exact M.algebraMap_mem (⟨a,hh⟩ : K)
  exact h.common_fiber ρ (labelIn K x) hρ he hx hc (oriented_fg k a b c x)
    h₀ (polynomialLabels_mem (D := M.restrictScalars k) h₀ P) h₁ hb

end Control
end Septic

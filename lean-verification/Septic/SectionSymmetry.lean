import Septic.ModelAction
import Septic.PairAction

/-! Записка 44, §9. После двух сечений и переноса их параметров
в поле констант по-прежнему реализуются все чётные перестановки. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F k Ω : Type} [Field F] [Field k] [Field Ω] [Algebra F Ω] [Algebra k Ω]
    [CharZero Ω] [IsAlgClosed F] [IsAlgClosed Ω]
    {p q t u f g h : Ω} {x : Label → Ω}

theorem section_symmetry (r : PairAction F x p q)
    (ht : Transcendental (parameterModel (labelField F x) p q) t)
    (hu : Transcendental (parameterModel (labelField F x) p q)⟮t⟯ u)
    (hy : Function.Injective (criticalImage p q x))
    (hf : f ∈ invariantCross F (criticalImage p q x))
    (hg : g ∈ invariantCross F (criticalImage p q x))
    (hh : h ∈ invariantCross F (criticalImage p q x))
    (hi : AlgebraicIndependent F ![f,g]) (hn : Transcendental F⟮f,g⟯ h)
    (σ : Ω ≃ₐ[F] Ω) (hs : ∀ i, σ (x i) = x i)
    (hc : ∀ a : k, IsAlgebraic F⟮t,f+t*h⟯⟮u,g+u*h⟯ (σ.symm (algebraMap k Ω a))) :
    PairAction k x (σ p) (σ q) := by
  let A := labelField F x
  let E := parameterModel A p q
  have hl := (invariantCross_le F hy).trans (critical_mem F x p q)
  intro π
  obtain ⟨γ,hp,hq,hx⟩ := r π
  obtain ⟨μ,hμ⟩ := parameter_action γ π.val hx hp hq
  have he {a : Ω} (ha : a ∈ invariantCross F (criticalImage p q x)) :
      (μ ⟨a,hl ha⟩ : Ω) = a :=
    (hμ _).trans (fix_invariantCross γ π.val (critical_permutation γ π.val hx hp hq) ha)
  obtain ⟨τ,hτ,hd⟩ := double_section (hl hf) (hl hg) (hl hh) hi hn ht hu μ
    (he hf) (he hg) (he hh)
  have he' {a : Ω} (ha : a ∈ E) : τ a = γ a := (hτ ⟨a,ha⟩).trans (hμ _)
  let e := σ.symm.toRingEquiv.trans (τ.trans σ.toRingEquiv)
  have heq (a : Ω) : e (σ a) = σ (τ a) := by
    change σ (τ (σ.symm (σ a))) = _
    rw [σ.symm_apply_apply]
  have hk (a : k) : e (algebraMap k Ω a) = algebraMap k Ω a := by
    change σ (τ (σ.symm _)) = _
    rw [hd _ (hc a),σ.apply_symm_apply]
  have hm (i : Label) : x i ∈ E := parameterModel_mem
    (subset_adjoin F _ (Set.mem_range_self i))
  refine ⟨AlgEquiv.ofRingEquiv hk,?_,?_,fun i => ?_⟩
  · exact (heq p).trans (congrArg σ ((he' (mem_adjoin_pair_left A p q)).trans hp))
  · exact (heq q).trans (congrArg σ ((he' (mem_adjoin_pair_right A p q)).trans hq))
  · have hj := heq (x i)
    rw [hs,he' (hm i),hx,hs] at hj
    exact hj

end Septic

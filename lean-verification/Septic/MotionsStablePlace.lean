import Septic.MotionsStableModel
import Septic.MotionsPencilResidue

/-! Записка 61. §6. Инвариантное сечение с независимыми вычетами заданных функций и без потери конечного набора ненулевых значений. -/
namespace Septic.Motions
open IntermediateField Cardinal Places HasseWitt Torus
open scoped Classical IntermediateField
variable {k E G : Type} [Field k] [Field E] [Group G] [Algebra k E]
    {ρ : G →* (E ≃ₐ[k] E)} {T : Set E} {ι : Type} {v : ι → E} {f g : E}

set_option maxHeartbeats 1500000 in
theorem stable_place [CharZero k] [IsAlgClosed k] [Algebra ℚ k] [Finite G] [Finite ι]
    (hk : ℵ₀ ≤ Algebra.trdeg ℚ k) (he : (⊤ : IntermediateField k E).FG) (ht : T.Finite)
    (hi : AlgebraicIndependent k ![f,g]) (hv : AlgebraicIndependent k (Sum.elim ![f] v))
    (hf : ∀ σ, ρ σ f = f) (hg : ∀ σ, ρ σ g = g) :
    ∃ (V : ValuationSubring E) (_ : Algebra k (Resid V)) (w : ι → Resid V) (a b : k),
      (∀ c, Reduces V (algebraMap k E c) (algebraMap k (Resid V) c)) ∧
      (∀ x ∈ T, ∃ z, Reduces V x z ∧ (x ≠ 0 → z ≠ 0)) ∧
      (∀ σ x, V.valuation (ρ σ x) = V.valuation x) ∧
      (∀ i, Reduces V (v i) (w i)) ∧ AlgebraicIndependent k w ∧
      algebraMap k E b - (f + algebraMap k E a * g) ≠ 0 ∧
      Reduces V (algebraMap k E b - (f + algebraMap k E a * g)) 0 := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨S,hs,hl,hS,hs'⟩ := stable_model ρ he
    (((ht.union (Set.finite_range v)).insert g).insert f)
  letI : Algebra ℚ E := ((algebraMap k E).comp (algebraMap ℚ k)).toAlgebra
  letI : IsScalarTower ℚ k E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨F,_,_,_,_,_,u,hu,hb⟩ := Ninety.two_constants hk hs
  let B := adjoin F S
  let x : B := ⟨f,subset_adjoin F S (hl (Or.inl rfl))⟩
  let y : B := ⟨g,subset_adjoin F S (hl (Or.inr (Or.inl rfl)))⟩
  let z (i : ι) : B := ⟨v i,subset_adjoin F S
    (hl (Or.inr (Or.inr (Or.inr (Set.mem_range_self i)))))⟩
  have hxy : AlgebraicIndependent F ![x,y] := by
    apply AlgebraicIndependent.of_comp B.val
    rw [show B.val ∘ ![x,y] = ![f,g] by funext l;fin_cases l <;> rfl]
    exact hi.restrictScalars (algebraMap F k).injective
  have hxz : AlgebraicIndependent F (Sum.elim ![x] z) := by
    apply AlgebraicIndependent.of_comp B.val
    rw [show B.val ∘ Sum.elim ![x] z = Sum.elim ![f] v by
      funext l
      cases l with
      | inl i => fin_cases i;rfl
      | inr i => rfl]
    exact hv.restrictScalars (algebraMap F k).injective
  have hB : adjoin k (Set.range (algebraMap B E)) = ⊤ := by
    apply top_le_iff.mp
    rw [← hS]
    exact adjoin.mono k _ _ (fun b h => ⟨⟨b,subset_adjoin F S h⟩,rfl⟩)
  let a := algebraMap k E (u 1)
  let M := B⟮a⟯
  obtain ⟨V,j,hr,hn,h0,hc,_,hσ⟩ := pencil hu hb hxy hB
  obtain ⟨r,hr'⟩ := constant_map hc
  letI := r.toAlgebra
  refine ⟨V,_,j ∘ algebraMap B M ∘ z,u 1,u 0,hr',?_,?_,fun i => hr (algebraMap B M (z i)),
    pencil_residue hu hb hxz hr' j hr h0,hn,h0⟩
  · intro l h
    let b : B := ⟨l,subset_adjoin F S (hl (Or.inr (Or.inr (Or.inl h))))⟩
    exact ⟨_,hr (algebraMap B M b),fun hne => (map_ne_zero _).mpr
      ((map_ne_zero _).mpr (fun e => hne (congrArg Subtype.val e)))⟩
  intro σ
  have hfix : ρ σ (algebraMap k E (u 0) - (f + a * g)) =
      algebraMap k E (u 0) - (f + a * g) := by
    unfold a
    rw [map_sub,map_add,map_mul,hf,hg,(ρ σ).commutes,(ρ σ).commutes]
  exact (hσ (ρ σ).toRingEquiv (model_stable (k:=k) (F:=F) (σ:=ρ σ) (hs' σ))
    hfix (ρ σ).commutes).1

end Septic.Motions

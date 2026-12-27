import Septic.DiagramPlace

/-! Записка 47. Устранение произвольной нумерации корней
с помощью автоморфизма, переставляющего свободные координаты. -/
namespace Septic.Diagram
variable {M : Type} [Field M]

def comapEquiv (V : ValuationSubring M) (σ : M ≃+* M) :
    V ≃+* V.comap σ.toRingHom where
  toFun x := ⟨σ.symm x,by
    apply ValuationSubring.mem_comap.mpr
    change σ (σ.symm _) ∈ V
    rw [σ.apply_symm_apply]
    exact x.property⟩
  invFun x := ⟨σ x,ValuationSubring.mem_comap.mp x.property⟩
  left_inv x := Subtype.ext (σ.apply_symm_apply _)
  right_inv x := Subtype.ext (σ.symm_apply_apply _)
  map_add' x y := Subtype.ext (map_add σ.symm _ _)
  map_mul' x y := Subtype.ext (map_mul σ.symm _ _)

theorem comap_reduces {V : ValuationSubring M} {x : M} {a : Resid V}
    (σ : M ≃+* M) (h : Reduces V (σ x) a) :
    Reduces (V.comap σ.toRingHom) x
      (IsLocalRing.ResidueField.mapEquiv (comapEquiv V σ) a) := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨comapEquiv V σ u,?_,?_⟩
  · exact (congrArg σ.symm hu).trans (σ.symm_apply_apply x)
  · rw [IsLocalRing.ResidueField.mapEquiv_apply,IsLocalRing.ResidueField.map_residue]; rfl

namespace Sample
variable {V : ValuationSubring M} {j : F →+* Resid V} {a b c : M} {x T : Label → M}

theorem ordered_place [IsAlgClosed M] {E : Type} [Field E] [Algebra E M]
    (hi : AlgebraicIndependent ℤ (Sum.elim T ![a,b,c])) (hx : RootLabels a b c x)
    (ht : IsTranscendenceBasis E T) (hu : ∀ i, x i ∈ Set.range (algebraMap E M))
    (ha : a ∈ Set.range (algebraMap E M)) (hb : b ∈ Set.range (algebraMap E M))
    (hc : c ∈ Set.range (algebraMap E M)) :
    ∃ (V : ValuationSubring M) (j : F →+* Resid V) (e : Equiv.Perm Label),
      AtSample V j a b c (x ∘ e) (T ∘ e) := by
  obtain ⟨V,j,e,h⟩ := sample_place hi hx
  obtain ⟨σ,hσ⟩ := extend_between_bases (ht.comp_equiv e) ht
  let τ := σ.toRingEquiv
  have hh {z : M} (hz : z ∈ Set.range (algebraMap E M)) : τ z = z := by
    obtain ⟨z,rfl⟩ := hz
    exact σ.commutes z
  refine ⟨_,(IsLocalRing.ResidueField.mapEquiv (comapEquiv V τ)).toRingHom.comp j,e,
    comap_reduces τ ?_,comap_reduces τ ?_,comap_reduces τ ?_,
    fun i => comap_reduces τ ?_,fun i => comap_reduces τ ?_⟩
  · rw [hh ha];exact h.first
  · rw [hh hb];exact h.second
  · rw [hh hc];exact h.third
  · rw [Function.comp_apply,hh (hu (e i))];exact h.labels i
  · rw [show τ ((T ∘ e) i) = T i from hσ i];exact h.right i

end Sample
end Septic.Diagram

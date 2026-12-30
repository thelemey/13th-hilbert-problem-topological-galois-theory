import Septic.MotionsIncidenceTransport
import Septic.MotionsRankBertini

/-! Записка 61. §6. Свободные координаты многообразия инцидентности после исключения столбца. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField Cardinal
open scoped Classical IntermediateField TensorProduct
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z : I → M} {H : J → MvPolynomial I k} {j : J}

theorem Incident.free (h : Incident H A z) (hj : aeval z (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) :
    AlgebraicIndependent (adjoin k (Set.range z)) (offColumn A j) := by
  let f : (I × {l : J // l ≠ j}) ⊕ I → I × J :=
    Sum.elim (fun l => (l.1,l.2.val)) fun i => (i,j)
  have he : Function.Injective f := by
    rintro (⟨i,l⟩|i) (⟨u,q⟩|u) <;> simp [f]
    · exact fun h₁ h₂ => ⟨h₁,Subtype.ext h₂⟩
    · exact fun _ hh => (l.property hh).elim
    exact fun _ hh => (q.property hh.symm).elim
  have hh : exchangeColumn A j z ∘ f = Sum.elim (offColumn A j) z := by
    funext l
    rcases l with ⟨i,l⟩|i
    · simp [f,exchangeColumn,l.property,offColumn]
    simp [f,exchangeColumn]
  have hu := (h.exchange hj hi).comp f he
  rw [hh] at hu
  exact algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hu).2

omit [Fintype I] in
theorem Incident.free_generate (h : Incident H A z) (hj : aeval z (H j) ≠ 0)
    (hg : adjoin k (Set.range A ∪ Set.range z) = ⊤) :
    adjoin (adjoin k (Set.range z)) (Set.range (offColumn A j)) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  change x ∈ (adjoin (adjoin k (Set.range z)) (Set.range (offColumn A j))).restrictScalars k
  rw [adjoin_adjoin_left,Set.union_comm]
  have he : Set.range (exchangeColumn A j z) ⊆ Set.range (offColumn A j) ∪ Set.range z := by
    rintro _ ⟨⟨i,l⟩,rfl⟩
    by_cases hl : l = j
    · exact Or.inr ⟨i,by simp [exchangeColumn,hl]⟩
    exact Or.inl ⟨(i,⟨l,hl⟩),by simp [exchangeColumn,hl,offColumn]⟩
  have ht := h.field_eq hj
  rw [cutPoint,cutBase,adjoin_adjoin_left,hg] at ht
  exact adjoin.mono k _ _ he (show x ∈ adjoin k (Set.range (exchangeColumn A j z)) by rw [← ht];trivial)

end Septic.Motions

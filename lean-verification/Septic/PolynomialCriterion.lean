import Septic.Compression
import Septic.FixedWitness

/-! Записка 39, §§2–4. Полевой смысл условия на тройку без
дифференциального критерия. Отдельно предполагается реализация группы
Галуа на семи корнях. Степень каждого корня выводится из действия. -/

namespace Septic
open MulAction IntermediateField Polynomial
open scoped IntermediateField

variable {E M k : Type} [Field E] [Field M] [Field k] [Algebra E M]

theorem moveLabel (i j : Label) : ∃ g : A7, g • i = j := by
  letI := AlternatingGroup.isMultiplyPretransitive Label
  letI : IsMultiplyPretransitive A7 Label 2 :=
    isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label]) (Nat.sub_le _ _)
  letI : IsPretransitive A7 Label := isPretransitive_of_is_two_pretransitive
  exact exists_smul_eq A7 i j

variable [IsGalois E M] {x : Label → M}
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (hρ : ∀ g i, ρ g (x i) = x (g • i))
    (hx : Function.Injective x)

include hρ hx in
theorem degree_seven (i : Label) : Module.finrank E E⟮x i⟯ = 7 := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have he : orbit (M ≃ₐ[E] M) (x i) = Set.range x := by
    ext z
    constructor
    · rintro ⟨σ,rfl⟩
      obtain ⟨g,rfl⟩ := ρ.surjective σ
      exact ⟨g • i, (hρ g i).symm⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨g,hg⟩ := moveLabel i j
      exact ⟨ρ g, (hρ g i).trans (congrArg x hg)⟩
  rw [degree_eq_orbit, he, ← Nat.card_congr (Equiv.ofInjective x hx)]
  simp [Label]

include hρ hx in
theorem polynomial_of_stabilizer (i : Label) {z : M}
    (hz : ∀ g ∈ stabilizer A7 i, ρ g z = z)
    (hn : ∃ g, ρ g z ≠ z) :
    ∃ P : E[X], 0 < P.natDegree ∧ P.natDegree < 7 ∧ aeval (x i) P = z := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hmem : z ∈ E⟮x i⟯ := by
    rw [← IsGalois.fixedField_fixingSubgroup E⟮x i⟯, fixing_simple, mem_fixedField_iff]
    intro σ
    obtain ⟨g,rfl⟩ := ρ.surjective σ
    intro hg
    exact hz g (mem_stabilizer_iff.mpr (hx ((hρ g i).symm.trans hg)))
  let pb := IntermediateField.adjoin.powerBasis (IsGalois.integral E (x i))
  obtain ⟨P,hd,he⟩ := pb.exists_eq_aeval ⟨z,hmem⟩
  have hev : aeval (x i) P = z := by
    have e := congrArg (E⟮x i⟯.val) he
    rw [← aeval_algHom_apply] at e
    exact e.symm
  have hp : 0 < P.natDegree := by
    by_contra! h
    obtain ⟨g,hg⟩ := hn
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h), aeval_C] at hev
    exact hg (by rw [← hev, AlgEquiv.commutes])
  rw [← pb.finrank, degree_seven ρ hρ hx i] at hd
  exact ⟨P,hp,hd,hev⟩

variable [Algebra k M] [Algebra k E] [IsScalarTower k E M]

/-- Field formulation of a faithful target of dimension at most two. -/
def HasCompression (k : Type) [Field k] [Algebra k M] (ρ : A7 ≃* (M ≃ₐ[E] M)) : Prop :=
  ∃ D : IntermediateField k M, Algebra.trdeg k D < 3 ∧
    (∀ g : A7, ∀ z ∈ D, ρ g z ∈ D) ∧
    (∀ g : A7, (∀ z ∈ D, ρ g z = z) → g = 1)

include hρ hx in
theorem compression_iff_polynomial (u : Triple) :
    HasCompression k ρ ↔
      ∃ P : E[X], 0 < P.natDegree ∧ P.natDegree < 7 ∧
        ¬ AlgebraicIndependent k ((fun i => aeval (x i) P) ∘ u) := by
  constructor
  · rintro ⟨D,hd,stable,faith⟩
    obtain ⟨g,hg⟩ := moveLabel 0 1
    have hn : g ∉ stabilizer A7 (0 : Label) := by
      intro h
      exact (by decide : (1 : Label) ≠ 0) (hg.symm.trans (mem_stabilizer_iff.mp h))
    obtain ⟨z,hz,hfix,hmove⟩ :=
      subfield_witness ρ.toMonoidHom D stable faith (stabilizer A7 (0 : Label)) hn
    obtain ⟨P,hp,hdeg,he⟩ := polynomial_of_stabilizer ρ hρ hx 0 hfix ⟨g,hmove⟩
    have hm (i : Label) : aeval (x i) P ∈ D := by
      obtain ⟨a,ha⟩ := moveLabel 0 i
      rw [← ha, ← hρ, aeval_algHom_apply, he]
      exact stable a z hz
    refine ⟨P,hp,hdeg,?_⟩
    intro hi
    let y : Fin 3 → D := fun j => ⟨aeval (x (u j)) P, hm (u j)⟩
    have hiy : AlgebraicIndependent k y := AlgebraicIndependent.of_comp D.val hi
    exact hd.not_ge (by simpa using hiy.cardinalMk_le_trdeg)
  · rintro ⟨P,hp,hd,hu⟩
    exact compression_of_dependent ρ.toMonoidHom hρ hx hp hd u hu

end Septic

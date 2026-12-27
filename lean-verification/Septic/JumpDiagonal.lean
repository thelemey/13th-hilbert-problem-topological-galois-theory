import Septic.DiagonalInside
import Septic.BaseChange

/-! Записка 42, §3. Уточнение теоремы 2.
При скачке внутри композита P = MF выделяются T = MD и R = T ∩ F.
Обе проекции действия на M и на D являются изоморфизмами. -/
namespace Septic
open Module IntermediateField

variable {k E M F P : Type} [Field k] [Field E] [Field M] [Field F] [Field P]
    [Algebra k E] [Algebra k M] [Algebra k F] [Algebra k P]
    [Algebra E M] [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower E M P] [IsScalarTower E F P] [CharZero E] [CharZero F]
    [IsGalois E M] [IsGalois F P] [FiniteDimensional E M]
    [FiniteDimensional E F] [FiniteDimensional F P]
    {δ : Derivation k E E} {d : Derivation k M M} {η : Derivation k F F}
    {u : Derivation k P P} {A : IntermediateField E M} {B : IntermediateField F P}

theorem jump_diagonal (ρ : A7 ≃* (M ≃ₐ[E] M))
    (hi : MeetInBase E M F P) (hg : adjoin F (Set.range (algebraMap M P)) = ⊤)
    (hm : ExtendsDerivation δ d) (hf : ExtendsDerivation δ η) (hv : ExtendsDerivation η u)
    (ha : finrank E A = 7) (hz : directionIndex hm A = 0) (hs : directionIndex hv B = 6) :
    ∃ (T : IntermediateField M P) (γ : (P ≃ₐ[F] P) →* (T ≃ₐ[E] T))
      (α : (P ≃ₐ[F] P) ≃* (M ≃ₐ[E] M))
      (β : (P ≃ₐ[F] P) ≃* (hv.field ≃ₐ[constants η] hv.field)),
      T = adjoin M (hv.field : Set P) ∧
      (∀ σ a, algebraMap M P (α σ a) = σ (algebraMap M P a)) ∧
      (∀ σ b, (β σ b : P) = σ b) ∧
      (∀ σ z, T.val (γ σ z) = σ (T.val z)) ∧
      (∀ x : T, x ∈ fixedField γ.range ↔ T.val x ∈ Set.range (algebraMap F P)) ∧
      finrank E (fixedField γ.range) = 2520 * finrank (constants δ) hf.field ∧
      MeetInBase E M (fixedField γ.range) T ∧
      adjoin (fixedField γ.range) (Set.range (algebraMap M T)) = ⊤ := by
  obtain ⟨α,hα⟩ := base_change_equiv (IsScalarTower.toAlgHom E M P) hg hi
  let τ := ρ.trans α.symm
  have hn : ¬NewConstant E d := by
    intro hn
    have := (directionIndex_six_iff ρ hm A ha).mpr hn
    omega
  have hn' : NewConstant F u := by
    by_contra he
    have := directionIndex_zero τ hv B he
    omega
  obtain ⟨_,hd,β,hβ⟩ := constants_full τ hv hn'
  letI := FiniteDimensional.trans E F P
  let hu := hf.trans hv
  letI := hu.degree_dvd.1
  let t := restricted (MonoidHom.id (P ≃ₐ[F] P)) hu.field (fun σ => constants_stable hv σ)
  obtain ⟨T,γ,ht,hγ,hr,he,hh⟩ := diagonal_inside (hm.regular_of_noNew hn)
    hu.field.val α t hα (fun _ _ => rfl)
  have he' : finrank (constants δ) hu.field = 2520 * finrank (constants δ) hf.field := by
    rw [show hu = hf.trans hv from rfl,hf.tower_degree hv,hd,mul_comm]
  refine ⟨T,γ,α,β,?_,hα,hβ,hγ,hr,he.trans he',hh⟩
  rw [ht]
  apply congrArg (adjoin M)
  ext z
  exact ⟨by rintro ⟨b,rfl⟩; exact b.property,fun h => ⟨⟨z,h⟩,rfl⟩⟩

end Septic

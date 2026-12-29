import Septic.SignedAction
import Septic.HamiltonPoints

/-! Записка 55. §7. Оценка 7! для поля разложения над произвольной базой и восстановление всех перестановок при равенстве. -/
namespace Septic.HasseWitt
open IntermediateField Polynomial Module Equiv
open scoped Classical IntermediateField
variable {K M : Type} [Field K] [Field M] [Algebra K M]
    {a b c : K} {x : Label → M}
    (hx : RootLabels (algebraMap K M a) (algebraMap K M b) (algebraMap K M c) x)
    (hg : adjoin K (Set.range x) = ⊤)

include hx hg

theorem generic_galois [CharZero K] : FiniteDimensional K M ∧ IsGalois K M := by
  letI : IsSplittingField K M (septic a b c) := by
    rw [isSplittingField_iff_intermediateField,rootSet_septic hx]
    refine ⟨?_,hg⟩
    apply (splits_id_iff_splits _).mp
    have he : (septic a b c).map (algebraMap K M) = sevenPolynomial x := by
      rw [septic_product hx]
      simp [septic]
    rw [he,sevenPolynomial,pointsPolynomial]
    exact splits_prod _ fun i _ => splits_X_sub_C _
  letI := IsSplittingField.finiteDimensional M (septic a b c)
  letI : Normal K M := Normal.of_isSplittingField (septic a b c)
  exact ⟨inferInstance,⟨⟩⟩

theorem generic_permutations :
    ∃ p : (M ≃ₐ[K] M) →* Perm Label, Function.Injective p ∧
      ∀ σ i, σ (x i) = x (p σ i) := by
  choose r hr using fun σ : M ≃ₐ[K] M =>
    perm_of_roots hx σ ⟨σ.commutes a,σ.commutes b,σ.commutes c⟩
  let p : (M ≃ₐ[K] M) →* Perm Label := {
    toFun := r
    map_one' := Equiv.ext fun i => hx.inj (hr 1 i).symm
    map_mul' := by
      intro σ τ
      apply Equiv.ext
      intro i
      apply hx.inj
      rw [← hr,Perm.mul_apply,← hr,← hr]
      rfl }
  refine ⟨p,?_,hr⟩
  intro σ τ he
  change r σ = r τ at he
  exact label_ext hg fun i => by rw [hr,hr,he]

theorem generic_degree [CharZero K] : finrank K M ≤ 5040 ∧
    (finrank K M = 5040 → ∃ σ : Perm Label ≃* (M ≃ₐ[K] M), ∀ g i, σ g (x i) = x (g i)) := by
  obtain ⟨_,_⟩ := generic_galois hx hg
  obtain ⟨p,hp,he⟩ := generic_permutations hx hg
  have hh : Nat.card (Perm Label) = 5040 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    decide
  rw [← IsGalois.card_aut_eq_finrank,← hh]
  refine ⟨Nat.card_le_card_of_injective p hp,fun h => ?_⟩
  let φ := MulEquiv.ofBijective p ((Nat.bijective_iff_injective_and_card _).mpr ⟨hp,h⟩)
  refine ⟨φ.symm,fun g i => ?_⟩
  rw [he,show p (φ.symm g) = g from φ.apply_symm_apply g]

end Septic.HasseWitt

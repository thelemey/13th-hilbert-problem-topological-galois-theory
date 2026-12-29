import Septic.FrobeniusEven
import Septic.FrobeniusSplitting
import Septic.Simple

/-! Записка 54. §3. Если все чётные перестановки корней происходят из автоморфизмов надполей, они исчерпывают группу поля разложения. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety IntermediateField Module Equiv
open scoped Classical IntermediateField
variable {k K R : Type} [Field k] [Field K] [Field R] [Algebra K R]
    [CharP R 17] {s : K} {z : Label → R}

theorem only_even (k : Type) [Field k] [CharP k 17] [IsAlgClosed k]
    [Algebra k K] [Algebra k R] [IsScalarTower k K R]
    (hp : sevenPolynomial z = poly 14 (algebraMap K R s))
    (hi : Function.Injective z) (σ : R ≃ₐ[K] R) :
    ∃ g : A7, ∀ i, σ (z i) = z (g • i) := by
  have he (x : R) : (∃ i, z i = x) ↔ Ninety.f 14 x = algebraMap K R s := by
    rw [← sub_eq_zero,← eval_poly,← hp]
    simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,
      prod_eq_zero_iff,mem_univ,true_and,sub_eq_zero]
    exact exists_congr fun _ => eq_comm
  have hu (i : Label) : ∃ j, z j = σ (z i) := by
    apply (he _).mpr
    have hh := congrArg σ ((he (z i)).mp ⟨i,rfl⟩)
    simpa only [Ninety.f,map_mul,map_sub,map_one,map_ofNat,map_pow,σ.commutes] using hh
  obtain ⟨g,hg⟩ := perm_of_preserves hi σ σ.injective hu
  exact ⟨⟨g,even hp hi (σ.restrictScalars k) (σ.commutes _) g hg⟩,hg⟩

omit [CharP R 17] in
theorem labelled_group (hi : Function.Injective z) (hgen : adjoin K (Set.range z) = ⊤)
    (hu : ∀ g : A7, ∃ σ : R ≃ₐ[K] R, ∀ i, σ (z i) = z (g • i))
    (hd : ∀ σ : R ≃ₐ[K] R, ∃ g : A7, ∀ i, σ (z i) = z (g • i)) :
    ∃ π : A7 ≃* (R ≃ₐ[K] R), ∀ g i, π g (z i) = z (g • i) := by
  choose σ hσ using hu
  let φ : A7 →* (R ≃ₐ[K] R) := {
    toFun := σ
    map_one' := label_ext hgen (fun i => (hσ 1 i).trans (congrArg z (one_smul A7 i)))
    map_mul' := fun g u => label_ext hgen fun i => by
      change σ (g*u) (z i) = σ g (σ u (z i))
      rw [hσ,hσ,hσ,mul_smul] }
  have hin : Function.Injective φ := by
    intro g u hu'
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact hi ((hσ g i).symm.trans ((DFunLike.congr_fun
      (show σ g = σ u from hu') (z i)).trans (hσ u i)))
  have hon : Function.Surjective φ := by
    intro ρ
    obtain ⟨p,ht⟩ := hd ρ
    exact ⟨p,label_ext hgen fun i => (hσ p i).trans (ht i).symm⟩
  exact ⟨MulEquiv.ofBijective φ ⟨hin,hon⟩,hσ⟩

theorem full_splitting (k : Type) [Field k] [CharP k 17] [IsAlgClosed k]
    [Algebra k K] [Algebra k R] [IsScalarTower k K R]
    (hp : sevenPolynomial z = poly 14 (algebraMap K R s))
    (hi : Function.Injective z)
    (hu : ∀ g : A7, ∃ σ : R ≃ₐ[K] R, ∀ i, σ (z i) = z (g • i)) :
    let Y := labelField K z
    IsGalois K Y ∧ finrank K Y = 2520 ∧
      ∃ π : A7 ≃* (Y ≃ₐ[K] Y), ∀ g i, π g (labelIn K z i) = labelIn K z (g • i) := by
  intro Y
  obtain ⟨hf,hg⟩ := inside_galois hp hi
  let u := labelIn K z
  have hi' : Function.Injective u := fun _ _ he => hi (congrArg Y.val he)
  have he (g : A7) : ∃ σ : Y ≃ₐ[K] Y, ∀ i, σ (u i) = u (g • i) := by
    obtain ⟨σ,hσ⟩ := hu g
    refine ⟨σ.restrictNormal Y,fun i => Subtype.ext ?_⟩
    exact (σ.restrictNormal_commutes Y (u i)).trans (hσ i)
  obtain ⟨π,hπ⟩ := labelled_group hi' (labelIn_generate K z) he
    (only_even k (inside_equation hp) hi')
  refine ⟨hg,?_,π,hπ⟩
  rw [← IsGalois.card_aut_eq_finrank,← Nat.card_congr π.toEquiv,order_A7]

end Septic.Frobenius

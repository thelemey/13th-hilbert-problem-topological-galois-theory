import Septic.OrientedBase
import Septic.PolynomialCriterion

/-! Записка 39, §1. Группа Галуа и неприводимость нормальной формы
септики. Доказательство не предполагает заданного действия на корнях. -/
namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem monic_septic (a b c : K) : (septic a b c).Monic := by
  simp only [septic,add_assoc]
  apply monic_X_pow_add
  compute_degree!

theorem septic_minpoly [IsGalois K Ω] {a b c : K} {x : Label → Ω}
    (hx : RootLabels (algebraMap K Ω a) (algebraMap K Ω b) (algebraMap K Ω c) x)
    (ρ : A7 ≃* (Ω ≃ₐ[K] Ω)) (hρ : ∀ g i, ρ g (x i) = x (g • i)) (i : Label) :
    septic a b c = minpoly K (x i) := by
  have hi := IsGalois.integral K (x i)
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (monic_septic _ _ _)
  · apply minpoly.dvd
    simpa [septic,f] using hx.roots i
  · rw [← IntermediateField.adjoin.finrank hi,degree_seven ρ hρ hx.inj i,degree_septic]

variable {k : Type} [Field k] [Algebra k Ω] [CharZero Ω] [IsAlgClosed Ω]
    {a b c : Ω} {x : Label → Ω}

abbrev septicField (k : Type) [Field k] [Algebra k Ω] (a b c : Ω) (x : Label → Ω) :=
  labelField (orientedBase k a b c x) x

theorem septic_group (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let B := orientedBase k a b c x
    let L := septicField k a b c x
    FiniteDimensional B L ∧ IsGalois B L ∧
      ∃ ρ : A7 ≃* (L ≃ₐ[B] L), ∀ g i, ρ g (labelIn B x i) = labelIn B x (g • i) := by
  intro B L
  obtain ⟨_,_,_,hr⟩ := over_coeff hx (coeff_le_oriented k a b c x)
  obtain ⟨hf,hg⟩ := label_galois hr
  refine ⟨hf,hg,signed_action hr.lift_K (labelIn_generate B x)
    (restrict_realizes hr (oriented_realizes h hx ht)) ?_⟩
  exact ⟨⟨delta x,delta_mem k a b c x⟩,Subtype.ext (delta_label B x).symm⟩

theorem oriented_irreducible (h : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg k Ω = 3) :
    let B := orientedBase k a b c x
    ∀ a' b' c' : B, (a' : Ω) = a → (b' : Ω) = b → (c' : Ω) = c →
    Irreducible (septic a' b' c') := by
  intro B a' b' c' ha hb hc
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group h hx ht
  have hr : RootLabels (algebraMap B Ω a') (algebraMap B Ω b') (algebraMap B Ω c') x := by
    change RootLabels (a' : Ω) (b' : Ω) (c' : Ω) x
    rw [ha,hb,hc]
    exact hx
  rw [septic_minpoly hr.lift_K ρ hρ 0]
  exact minpoly.irreducible (IsGalois.integral B _)

end Septic

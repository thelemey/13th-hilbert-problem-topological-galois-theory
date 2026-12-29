import Septic.CandidateNumber
import Septic.EightNormalizations

/-! Записка 51. Полный конечный список на заданной кривой для дробей, отношения значений которых являются квадратами. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}
open Descent
variable {G : Frame F} {r : F}
variable {z : F}
namespace Estimates
variable (H : Estimates F X i)

theorem full_size : (fullList H.V H.U).card ≤ 8*H.N := full_list_bound _ _

variable [CharZero F] [IsAlgClosed F] {D : F} {Z T : Label → M}

def AdmissibleRatio (k : Type) [Field k] [Algebra k F] (X : Label → M) (B : Frame F) (D : F) :=
  Transcendental k D ∧ ∃ T Z, B.On X T ∧
    (∀ i, (1-algebraMap F M D*T i^2)*Z i = 1-T i^2) ∧ SquareRatios Z

theorem on_list (h : Hamilton X) (hp : ∏ i, X i = -1) (hr : AdmissibleRatio k X B D) :
    criticalData B ∈ criticalList H.V H.U ∧
    (projectiveData (entries B),D) ∈ fullList H.V H.U ∧
    ∃ s : F, D*s^2 = 1 ∧
      (¬ special F ⊆ supportFour B s →
        criticalData B ∈ (ordinaryPairs H.V).image criticalOf ∧ 2 ∣ finrank F⟮X i⟯ M) := by
  obtain ⟨hd,T,Z,he,hz,hq⟩ := hr
  obtain ⟨s,hs,ht,hc,hl⟩ := test_equation hd H.moving h hp he hz hq i
  have hh := regular_of_trans ht
  obtain ⟨hu,hv⟩ := H.contained hl
  have hm := pairing_mem hh hu hv
  refine ⟨mem_image.mpr ⟨_,hm,critical_of_pair hh B⟩,
    mem_biUnion.mpr ⟨_,hm,?_⟩,s,hs,fun hn => ?_⟩
  · rw [show D = (s^2)⁻¹ from eq_inv_of_mul_eq_one_left hs]
    exact normalized_mem hh B
  exact ⟨mem_image.mpr ⟨pairing B s,mem_biUnion.mpr ⟨supportFour B s,
    mem_powersetCard.mpr ⟨hv hn,hc⟩,pair_in_splits hh B⟩,critical_of_pair hh B⟩,
    (H.forced_even hc hl hn).2⟩

def feasible (k : Type) [Field k] (X : Label → M) (F : Type)
    [Field F] [Algebra F M] [Algebra k F] : Set (FullData F) :=
  {z | ∃ (B : Frame F) (D : F), AdmissibleRatio k X B D ∧ z = (projectiveData (entries B),D)}

theorem finite_test (k : Type) [Field k] [Algebra k F] (h : Hamilton X) (hp : ∏ i, X i = -1) :
    (feasible k X F).Finite ∧ (feasible k X F).ncard ≤ 8*H.N := by
  have he : feasible k X F ⊆ ↑(fullList H.V H.U) := by
    rintro z ⟨B,D,hr,rfl⟩
    exact (H.on_list h hp hr).2.1
  refine ⟨(finite_toSet _).subset he, (Set.ncard_le_ncard he).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact H.full_size

end Estimates

end Septic.Parameters

import Septic.JetCRT
import Septic.TraceBasis

/-! Записка 40, предложение 5. Коэффициенты из аффинного кольца
дают образующий в поле степени семь. Достаточно различия значений
в одной точке, чтобы исключить константную по корням подстановку. -/
namespace Septic
open Module IntermediateField

variable {E A : Type} [Field E] [Field A] [Algebra E A] [FiniteDimensional E A]
    {R S : Type} [CommRing R]

theorem power_sum_in_base (ha : finrank E A = 7) {z : A}
    (hz : z ∉ (⊥ : IntermediateField E A)) (a : Fin 7 → E)
    (h : ∑ j : Fin 7, a j • z^j.val ∈ (⊥ : IntermediateField E A)) :
    ∀ j : Fin 7, j ≠ 0 → a j = 0 := by
  obtain ⟨b,hb⟩ := mem_bot.mp h
  have hi := linearIndependent_pow (K := E) z
  rw [generates_seven E ha hz] at hi
  let c (j : Fin 7) := a j - if j = 0 then b else 0
  have he : ∑ j : Fin 7, c j • z^j.val = 0 := by
    simp only [c,sub_smul,Finset.sum_sub_distrib,← hb,ite_smul,zero_smul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,Fin.val_zero,pow_zero]
    rw [Algebra.smul_def,mul_one,sub_self]
  intro j hj
  simpa only [c,if_neg hj,sub_zero] using Fintype.linearIndependent_iff.mp hi c he j

variable [Finite S] (m : S → Ideal R) [∀ s, (m s).IsMaximal]
    (hm : Function.Injective m) (r : S → ℕ)

include hm in
theorem jet_generator (f : R →+* E) (hf : Function.Injective f)
    (ha : finrank E A = 7) {z : A} (hz : z ∉ (⊥ : IntermediateField E A))
    (x y : ∀ s, Fin 7 → Jet (m s) (r s))
    (hx : ∀ s, Function.Injective (residue (m s) (r s) ∘ x s))
    (hy : ∃ s, Function.Injective (residue (m s) (r s) ∘ y s)) :
    ∃ a : Fin 7 → R,
      (∀ s i, ∑ j : Fin 7, Ideal.Quotient.mk (m s ^ (r s + 1)) (a j) *
        x s i ^ j.val = y s i) ∧
      let u := ∑ j : Fin 7, f (a j) • z^j.val
      u ∉ (⊥ : IntermediateField E A) ∧ (minpoly E u).natDegree = 7 := by
  obtain ⟨a,h⟩ := jet_simultaneous m hm r x y hx
  refine ⟨a,h,?_⟩
  intro u
  suffices hu : u ∉ (⊥ : IntermediateField E A) from ⟨hu,generates_seven E ha hu⟩
  intro hu
  have he (j : Fin 7) (hj : j ≠ 0) : a j = 0 :=
    hf ((power_sum_in_base ha hz (f ∘ a) hu j hj).trans (map_zero _).symm)
  obtain ⟨s,hs⟩ := hy
  have hc (i : Fin 7) : y s i = Ideal.Quotient.mk (m s ^ (r s + 1)) (a 0) := by
    rw [← h,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      rw [he j hj,map_zero,zero_mul]
  exact (by decide : (0 : Fin 7) ≠ 1)
    (hs (congrArg (residue (m s) (r s)) ((hc 0).trans (hc 1).symm)))

end Septic

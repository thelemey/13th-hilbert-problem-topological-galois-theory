import Septic.RadicalSigns

/-! Записка 43, лемма 4. Проекция на одну координату
выражается через смену знака. -/
namespace Septic
open Finset

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {l : Label → Ω}

def SeparateSigns (F : Type) [Field F] [Algebra F Ω] (l : Label → Ω) : Prop :=
  (∀ i, l i ≠ 0) ∧ ∀ i, ∃ σ : Ω ≃ₐ[F] Ω, σ (l i) = -l i ∧ ∀ j, j ≠ i → σ (l j) = l j

noncomputable def signedSum (l : Label → Ω) (c : Label → F) :=
  ∑ j, algebraMap F Ω (c j)*l j

theorem signed_difference (i : Label) {σ : Ω ≃ₐ[F] Ω} (h : σ (l i) = -l i)
    (hf : ∀ j, j ≠ i → σ (l j) = l j) (c : Label → F) :
    signedSum l c - σ (signedSum l c) = 2 * algebraMap F Ω (c i) * l i := by
  rw [signedSum,map_sum,← sum_sub_distrib,sum_eq_single i]
  · rw [map_mul,σ.commutes,h]
    ring
  · intro j _ hj
    rw [map_mul,σ.commutes,hf j hj,sub_self]
  · simp

theorem signed_detect [CharZero Ω] (h : SeparateSigns F l) {c : Label → F}
    (hc : signedSum l c = 0) : c = 0 := by
  funext i
  obtain ⟨σ,hs,hf⟩ := h.2 i
  have he := signed_difference i hs hf c
  rw [hc,map_zero,sub_zero] at he
  have ht := (mul_eq_zero.mp he.symm).resolve_right (h.1 i)
  exact (map_eq_zero (algebraMap F Ω)).mp ((mul_eq_zero.mp ht).resolve_left two_ne_zero)

theorem signed_not_proportional [CharZero Ω] (h : SeparateSigns F l)
    {t c : Label → F} (hi : Function.Injective t) (hn : c ≠ 0)
    {i : Label} (hc : c i = 0) :
    signedSum l (fun j => t j*c j) ≠ algebraMap F Ω (t i) * signedSum l c := by
  intro he
  have hs : signedSum l (fun j => (t j-t i)*c j) = 0 := by
    simp only [signedSum,map_sub,map_mul,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum] at he ⊢
    exact sub_eq_zero.mpr he
  have hh := signed_detect h hs
  apply hn
  funext j
  by_cases hj : j = i
  · subst j; exact hc
  exact (mul_eq_zero.mp (congrFun hh j)).resolve_left (sub_ne_zero.mpr (hi.ne hj))

end Septic

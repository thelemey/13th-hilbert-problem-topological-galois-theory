import Septic.FrobeniusSeparate

/-! Записка 54. §3. Лемма 2 для нормирования произвольного ранга. У целых корней разные остатки, а общее значение трансцендентно. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety IsLocalRing
open scoped Classical
variable {M : Type} [Field M] {V : ValuationSubring M}
    {w : Label → M} {z : Label → Resid V} {l s c : M} {b t a : Resid V}
variable {k : Type} [Field k] [IsAlgClosed k] [Algebra k (Resid V)]
    {σ : A7 →* (M ≃+* M)} {τ : A7 →* (Resid V ≃ₐ[k] Resid V)}
    (he : ∀ g i, σ g (w i) = w (g • i))
    (hr : ∀ g x u, Reduces V x u → Reduces V (σ g x) (τ g u))

include he hr

omit [IsAlgClosed k] in
theorem ratios (hc : c ≠ 0) (hz : ∀ i, Reduces V (c*w i) (z i))
    (hn : ∀ i, z i ≠ 0) (g : A7) (i j : Label) :
    τ g (z i / z j) = z (g • i) / z (g • j) := by
  have hh (r s) : Reduces V (w r/w s) (z r/z s) := by
    simpa only [mul_div_mul_left _ _ hc] using (hz r).div (hz s) (hn s)
  have ht := hr g _ _ (hh i j)
  rw [map_div₀,he,he] at ht
  exact ht.unique (hh _ _)

variable (hp : sevenPolynomial w = poly l s) (hl : Reduces V l b)
    (h₇ : (7 : Resid V) ≠ 0)
include hp hl h₇

theorem integral_seven :
    ∃ z : Label → Resid V, ∀ i, Reduces V (w i) (z i) := by
  letI : Infinite (Resid V) := Infinite.of_injective _ (algebraMap k (Resid V)).injective
  obtain ⟨c,a,z,hc,ha,hz,hn⟩ := normalized V w
  have ha' : a ≠ 0 := by
    rintro rfl
    obtain ⟨j,hj⟩ := hn.resolve_left (not_not.mpr rfl)
    obtain ⟨t,_,ht,hf⟩ := scale_reduction hp hl hc ha hz
    have hu (i) : z i ^ 7 = t := by
      have hh := ht i
      simp only [scaled,sub_zero,zero_mul] at hh
      rw [← hh]
      ring
    have ht' : t ≠ 0 := by rw [← hu j];exact pow_ne_zero _ hj
    have hm (i) : z i ≠ 0 := fun h => ht' (by rw [← hu i,h];norm_num)
    have he' := ratios_constant (ratios he hr hc hz hm) hu ht'
    exact hj (collapse h₇ hf he' j).1
  refine ⟨fun i => z i/a, fun i => ?_⟩
  have hh := (hz i).div ha ha'
  rwa [mul_div_cancel_left₀ _ hc] at hh

theorem reduce_seven {p : k} (hb : b = algebraMap k (Resid V) p) :
    ∃ (z : Label → Resid V) (t : Resid V), (∀ i, Reduces V (w i) (z i)) ∧ Reduces V s t ∧
      (∀ g i, τ g (z i) = z (g • i)) ∧ Function.Injective z ∧
      sevenPolynomial z = poly b t ∧ Transcendental k t := by
  letI : Infinite (Resid V) := Infinite.of_injective _ (algebraMap k (Resid V)).injective
  obtain ⟨z,hz⟩ := integral_seven he hr hp hl h₇
  have he' (g i) : τ g (z i) = z (g • i) := by
    have hh := hr g _ _ (hz i)
    rw [he] at hh
    exact hh.unique (hz _)
  have hh (i) : Reduces V (1 * w i) (z i) := by rw [one_mul];exact hz i
  obtain ⟨t,hs,ht,hf⟩ := scale_reduction hp hl one_ne_zero (Reduces.one V) hh
  rw [one_pow,one_mul] at hs
  have hi := separate h₇ he' hf
  refine ⟨z,t,hz,hs,he',hi,specialized hf,moving (l:=p) he' hi ?_⟩
  intro i
  rw [← hb]
  simpa only [scaled,Ninety.f,one_mul] using ht i

omit h₇ in
theorem reduce_at_seventeen [CharP (Resid V) 17] (hb : b = 14) :
    ∃ (z : Label → Resid V) (t : Resid V), (∀ i, Reduces V (w i) (z i)) ∧ Reduces V s t ∧
      (∀ g i, τ g (z i) = z (g • i)) ∧ Function.Injective z ∧
      sevenPolynomial z = poly 14 t ∧ Transcendental k t := by
  have h₇ : (7 : Resid V) ≠ 0 := by
    exact_mod_cast (show (↑(7:ℕ) : Resid V) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)
  subst b
  have hmap : (14:Resid V) = algebraMap k (Resid V) (14:k) := by rw [map_ofNat]
  exact reduce_seven he hr hp hl h₇ hmap

end Septic.Frobenius

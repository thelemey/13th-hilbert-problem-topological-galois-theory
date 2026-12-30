import Septic.PriceDrop

/-! Записка 58. §2. Простое ядро коразмерности один в факториальной алгебре. -/
namespace Septic.Price
open MvPolynomial Cardinal
open scoped Classical
variable {K A B : Type} [Field K] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B]

variable [UniqueFactorizationMonoid A]

theorem prime_zero (f : A →ₐ[K] B) (hn : ¬ Function.Injective f) :
    ∃ p, Prime p ∧ f p = 0 := by
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨x,hx,h₀⟩ := hn
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (h₀ rfl)
  | h₂ x hx' => exact False.elim ((hx'.map f).ne_zero hx)
  | h₃ a p ha hp ih =>
    rw [map_mul,mul_eq_zero] at hx
    exact hx.elim (fun h => ⟨p,hp,h⟩) (fun h => ih h ha)

theorem principal_kernel (f : A →ₐ[K] B) (hs : Function.Surjective f)
    (ht : Algebra.trdeg K A < ℵ₀) (hd : Algebra.trdeg K B + 1 = Algebra.trdeg K A) :
    ∃ p, Prime p ∧ ∀ a, f a = 0 ↔ p ∣ a := by
  obtain ⟨n,hn⟩ := lt_aleph0.mp ((trdeg_le_of_surjective f hs).trans_lt ht)
  rw [hn] at hd
  have hi : ¬ Function.Injective f := by
    intro hi
    have hh := trdeg_le_of_injective f hi
    rw [hn,← hd] at hh
    exact (Nat.not_succ_le_self n) (by exact_mod_cast hh)
  obtain ⟨p,hp,hz⟩ := prime_zero f hi
  let I := Ideal.span {p}
  let q := Ideal.Quotient.mkₐ K I
  letI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hI : ∀ a ∈ I, f a = 0 := by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,hz,zero_mul]
  let g := Ideal.Quotient.liftₐ I f hI
  have he : g.comp q = f := Ideal.Quotient.liftₐ_comp I f hI
  have hq : ¬ Function.Injective q := by
    intro hq
    apply hp.ne_zero
    apply hq
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl p))
  have hl := strict_drop q (Ideal.Quotient.mkₐ_surjective K I) hq ht
  have hg : Function.Surjective g := by
    intro b
    obtain ⟨a,rfl⟩ := hs b
    exact ⟨q a,DFunLike.congr_fun he a⟩
  have hj : Function.Injective g := by
    by_contra hn'
    have hb := strict_drop g hg hn' (hl.trans ht)
    obtain ⟨m,hm⟩ := lt_aleph0.mp (hl.trans ht)
    rw [hm,← hd] at hl
    rw [hn,hm] at hb
    exact (Nat.not_lt_of_ge (show n+1 ≤ m by exact_mod_cast hb)) (by exact_mod_cast hl)
  refine ⟨p,hp,fun a => ⟨fun ha => ?_,fun ha => hI a (Ideal.mem_span_singleton.mpr ha)⟩⟩
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hj
  rw [map_zero]
  exact (DFunLike.congr_fun he a).trans ha

end Septic.Price

import Septic.FrobeniusScale
import Septic.FrobeniusUnity

/-! Записка 54. §3. Если весь слой слился в одну точку, обе отмеченные критические точки совпадают с ней. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety IntermediateField
open scoped Classical
variable {k R : Type} [Field k] [Field R] [Algebra k R] [IsAlgClosed k]
    {τ : A7 →* (R ≃ₐ[k] R)} {z : Label → R} {b t a : R}

variable [Infinite R] (h₇ : (7:R) ≠ 0)
include h₇

theorem collapse (hp : ∀ v, ∏ i, (v-z i) = scaled b a v - t)
    (he : ∀ i j, z i = z j) (i : Label) : z i = 0 ∧ z i = a := by
  let P : R[X] := X^4*(X-C a)^2*(X-C (a*b))-C t
  have hh : (X-C (z i))^7 = P := by
    apply Polynomial.funext
    intro v
    have hu := hp v
    rw [prod_congr rfl (fun j _ => congrArg (v-·) (he j i)),prod_const,
      card_univ,show Fintype.card Label = 7 from rfl] at hu
    simpa [P,scaled] using hu
  have h (x : R) (hx : x = 0 ∨ x = a) : z i = x := by
    have hn : (derivative P).eval x = 0 := by
      rcases hx with rfl|rfl <;> simp [P,derivative_mul,derivative_pow]
    have hu : 7*(x-z i)^6 = 0 := by
      rw [← hh] at hn
      simpa [derivative_pow] using hn
    by_contra hn
    exact pow_ne_zero 6 (sub_ne_zero.mpr (Ne.symm hn)) ((mul_eq_zero.mp hu).resolve_left h₇)
  exact ⟨h _ (.inl rfl),h _ (.inr rfl)⟩

omit [IsAlgClosed k] in
theorem separate (he : ∀ g i, τ g (z i) = z (g • i))
    (hp : ∀ v, ∏ i, (v-z i) = scaled b 1 v - t) : Function.Injective z := by
  by_contra hn
  obtain ⟨h₀,h₁⟩ := collapse h₇ hp (collision he hn) 0
  exact zero_ne_one (h₀.symm.trans h₁)

omit h₇ in
theorem specialized (hp : ∀ v, ∏ i, (v-z i) = scaled b 1 v - t) :
    sevenPolynomial z = poly b t := by
  apply Polynomial.funext
  intro v
  simpa [sevenPolynomial,pointsPolynomial,eval_prod,eval_poly,Ninety.f,scaled] using hp v

omit h₇ [Infinite R] in
theorem moving {l : k} (he : ∀ g i, τ g (z i) = z (g • i))
    (hi : Function.Injective z) (hp : ∀ i, Ninety.f (algebraMap k R l) (z i) = t) :
    Transcendental k t := by
  intro ht
  have hh := mem_algebraicClosure_iff.mpr ht
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k R)] at hh
  obtain ⟨s,rfl⟩ := mem_bot.mp hh
  have ha : IsAlgebraic k (z 0) := by
    apply IsIntegral.isAlgebraic
    refine ⟨poly l s,poly_monic l s,?_⟩
    change aeval (z 0) (poly l s) = 0
    rw [← eval_map_algebraMap,map_poly,eval_poly,hp,sub_self]
  obtain ⟨g,hg,_⟩ := SevenRelations.two 0 1 1 0 (by decide) (by decide)
  have h₀ := he g 0
  rw [hg,fixes_algebraic (τ g) ha] at h₀
  exact (by decide : (0:Label) ≠ 1) (hi h₀)

end Septic.Frobenius

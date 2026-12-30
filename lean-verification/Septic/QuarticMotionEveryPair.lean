import Septic.QuarticMotionPlace
import Septic.MotionsNormalize

/-! Записка 62. §3. Безусловная реализация предела с комплексными значениями при заданной паре. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}

theorem fixed_ratios {y : Label → M} {r : constants D →+* Resid V}
    (hr : Preserves D V r) (hy : ∀ l, D (normed y 0 1 l) = 0)
    (hi : Function.Injective y) (hij : i ≠ j) : FixedRatios V y i j := by
  have hn : y 1 - y 0 ≠ 0 := sub_ne_zero.mpr (hi.ne (by decide))
  have hs : Function.Injective (normed y 0 1) := by
    intro l m h
    rw [normed,normed,div_eq_div_iff hn hn] at h
    exact hi (sub_left_inj.mp (mul_right_cancel₀ hn h))
  apply ratios_affine (v:=-(y 1 - y 0)⁻¹*y 0) (ratios hr hy hs hij) (inv_ne_zero hn)
  intro l
  rw [normed,div_eq_mul_inv]
  ring

variable [CharZero M]

theorem every_pair (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hy : Function.Injective (values x (quartic u v w)))
    (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0) (hij : i ≠ j) :
    ∃ (V : ValuationSubring M) (r : constants D →+* Resid V) (q : Label → Resid V),
      Preserves D V r ∧ (∀ l, Reduces V (x l) (q l)) ∧ q i = q j ∧
      Hamilton q ∧ (∏ l, q l = -1) ∧ (univ.image q).card = 4 ∧
      (∀ l, q l ≠ 0) ∧ ∃ α β γ : Resid V, Reduces V u α ∧ Reduces V v β ∧ Reduces V w γ ∧
        quartic α β γ = factor q - C (∏ p ∈ univ.image q, p) := by
  obtain ⟨V,r,c,t,hr,ht,he,hn⟩ := collision_place hf hx hd hij
  letI : CharZero (Resid V) := residue_charZero r
  have h := fixed_ratios hr hs hy hij
  obtain ⟨q,hq,hq',hH,hp,hc,hu⟩ := input_limit hx h ht he hn
  exact ⟨V,r,q,hr,hq,hq',hH,hp,hc,hu,output_limit h hq hq' hH ⟨i,hu i⟩⟩

end Septic.QuarticMotion

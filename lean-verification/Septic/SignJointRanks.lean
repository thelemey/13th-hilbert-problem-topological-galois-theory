import Septic.SignFraction
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Septic.SignDerivative

/-! Записка 48, §8. Сдвиг одной и той же семёрки из строки III.
Координатные дифференцирования выбираются до сдвига. -/

namespace Septic.SignJet
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]

theorem row_one {x : Fin 7 → M} (hm : Algebra.trdeg k M = 3)
    (hi : Function.Injective x) (d : Fin 3 → Derivation k M M)
    (hd : (reduced3 x (fun j => d j ∘ x)).det ≠ 0) :
    ∃ s : k, s ≠ 0 ∧
      let v := fun i => x i + algebraMap k M s
      Function.Injective v ∧ Function.Injective (fun i => v i ^ 2) ∧
      rank k v = 3 ∧ rank k (fun i => v i ^ 2) = 3 := by
  obtain ⟨s,hs,hv,hv',hz,hz'⟩ :=
    SignShift.shift_square k x (fun j => d j ∘ x) hi hd
  let v := fun i => x i + algebraMap k M s
  have h₁ : (fun j => d j ∘ v) = (fun j => d j ∘ x) := by
    funext j i
    simp [v,Derivation.map_algebraMap]
  have h₂ : (fun j => d j ∘ (fun i => v i ^ 2)) =
      (fun j i => 2 * v i * (d j ∘ x) i) := by
    funext j i
    simp [v,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Derivation.map_algebraMap]
    ring
  refine ⟨s,hs,hv,hz,three hm hv d ?_,three hm hz d ?_⟩
  · change (reduced3 v (fun j => d j ∘ v)).det ≠ 0
    rw [h₁]
    exact hv'
  · change (reduced3 (fun i => v i ^ 2) (fun j => d j ∘ (fun i => v i ^ 2))).det ≠ 0
    rw [h₂]
    exact hz'

end Septic.SignJet

namespace Septic.SignFraction
open SignJet SignShift
variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q : M} {t b : Fin 7 → M}

def frac (t : Fin 7 → M) (p q : M) (i : Fin 7) := (t i-p)/(t i-q)

theorem unchanged (hp : p-q ≠ 0) (hn : ∀ i, t i-q ≠ 0) :
    ratio (frac t p q) = ratio t := by
  let w := fun i => t i-q
  have he (i j) : w i * w j * (frac t p q i - frac t p q j) = (p-q)*(t i-t j) := by
    unfold w frac
    field_simp [hn i,hn j]
    ring
  funext i
  have hw : w i*w 0*(w 1*w 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hn i) (hn 0)) (mul_ne_zero (hn 1) (hn 2))
  unfold ratio
  rw [← mul_div_mul_left _ _ hw,← mul_div_mul_left ((t i-t 0)*(t 1-t 2)) _
    (mul_ne_zero hp hp)]
  congr 1
  · rw [mul_mul_mul_comm (w i*w 0),he,he,mul_mul_mul_comm (p-q)]
  · rw [show w i*w 0*(w 1*w 2) = w i*w 2*(w 1*w 0) by ring,
      mul_mul_mul_comm (w i*w 2),he,he,mul_mul_mul_comm (p-q)]

def squared (t : Fin 7 → M) (p q : M) (i : Fin 7) := (frac t p q i)^2

theorem clear_derivative (δ : Derivation k M M) (i : Fin 7) (hn : t i-q ≠ 0) :
    scale t q * δ (squared t p q i) =
      rest t q i * (2*(t i-p)*((p-q)*δ (t i) - (t i-q)*δ p + (t i-p)*δ q)) := by
  rw [split_scale t q i, squared, pow_two, δ.leibniz, frac, δ.leibniz_div]
  simp only [smul_eq_mul,map_sub]
  field_simp
  ring

theorem actual [CharZero M] {u : M}
    (hi : AlgebraicIndependent k ![p,q,u])
    (hu : ∀ (δ : Derivation k M M) i, δ (t i) = b i * δ u)
    (ht : trial t b p q ≠ 0) :
    Function.Injective (squared t p q) ∧
    (∃ d : Fin 3 → Derivation k M M,
      (reduced3 (squared t p q) (fun j => d j ∘ squared t p q)).det ≠ 0) ∧
    ratio (frac t p q) = ratio t := by
  have hn (i) : t i-q ≠ 0 := by
    have hh : scale t q ≠ 0 := left_ne_zero_of_mul ht
    rw [split_scale t q i] at hh
    exact fun h => (right_ne_zero_of_mul hh) (by rw [h]; simp)
  have hp : p-q ≠ 0 := sub_ne_zero.mpr (hi.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  obtain ⟨d,hd⟩ := coordinates_of_independent hi
  let x := squared t p q
  let L := scale t q
  have hx : values t p q = fun i => L * (x i - 0) := by
    funext i
    unfold x squared frac values L
    rw [split_scale t q i,sub_zero]
    field_simp [hn i]
  have hv : speeds t b p q = fun j i => L * d j (x i) := by
    funext j i
    change _ = scale t q * d j (squared t p q i)
    rw [clear_derivative (d j) i (hn i),hu]
    have a : d j p = if (0 : Fin 3) = j then 1 else 0 := hd 0 j
    have c : d j q = if (1 : Fin 3) = j then 1 else 0 := hd 1 j
    have e : d j u = if (2 : Fin 3) = j then 1 else 0 := hd 2 j
    rw [a,c,e,speeds]
    congr 1
    rcases (by decide : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2) j with rfl | rfl | rfl
    all_goals simp <;> ring
  have hc : checkJet (jet (values t p q) (speeds t b p q)) ≠ 0 := right_ne_zero_of_mul ht
  rw [check_ne,hx,hv] at hc
  have hin : Function.Injective x := fun i j he =>
    hc.1 (congrArg (fun z => L * (z-0)) he)
  have hdet := hc.2
  rw [affine x (fun j i => d j (x i)) L 0, Matrix.det_smul] at hdet
  exact ⟨hin,⟨d,right_ne_zero_of_mul hdet⟩,
    unchanged hp hn⟩

end Septic.SignFraction

namespace Septic.SignFraction
open SignJet MvPolynomial
variable {k F M : Type} [Field k] [Field F] [Field M] [Algebra k F] [Algebra k M]
    [Algebra F M] [IsScalarTower k F M] [CharZero k] [CharZero M]

omit [CharZero k] [CharZero M] in
theorem triple {p q : M} {u : F} (hu : Transcendental k u)
    (hi : AlgebraicIndependent F ![p,q]) :
    AlgebraicIndependent k ![p,q,algebraMap F M u] := by
  let f : Fin 3 → Fin 2 ⊕ Fin 1 := ![.inl 0,.inl 1,.inr 0]
  have hf : Function.Injective f := by
    intro i j
    exact (by decide : ∀ i j, (![.inl 0,.inl 1,.inr 0] : Fin 3 → Fin 2 ⊕ Fin 1) i =
      (![.inl 0,.inl 1,.inr 0] : Fin 3 → Fin 2 ⊕ Fin 1) j → i = j) i j
  have he : Sum.elim ![p,q] (algebraMap F M ∘ ![u]) ∘ f = ![p,q,algebraMap F M u] := by
    funext j
    rcases (by decide : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2) j with rfl | rfl | rfl <;> rfl
  rw [← he]
  exact ((algebraicIndependent_iff_transcendental.mpr hu).sumElim_comp hi).comp f hf

def pair (k : Type) [Field k] [Algebra k M] (v : Fin 7 → M) (r : Cardinal) : Prop :=
  Function.Injective v ∧ Function.Injective (fun i => v i ^ 2) ∧
    rank k v = r ∧ rank k (fun i => v i ^ 2) = 3

set_option maxRecDepth 3500 in
set_option maxHeartbeats 600000 in
/-- Входы из леммы 2 записки 47. Сначала фиксируется параметр кривой.
Условие good может включать сопряжённость или ограничение на степень
подстановки. Выбор t и b один для всех независимых пар. -/
theorem together (hm : Algebra.trdeg k M = 3) {u : F} (hU : Transcendental k u)
    (good : (Fin 7 → F) → (Fin 7 → F) → Prop)
    (free : ∀ P : MvPolynomial (Fin 7 ⊕ Fin 7) M, P ≠ 0 →
      ∃ t b, good t b ∧
        eval (Sum.elim (algebraMap F M ∘ t) (algebraMap F M ∘ b)) P ≠ 0)
    (data : ∀ t b, good t b →
      Function.Injective (algebraMap F M ∘ t) ∧ rank k (algebraMap F M ∘ t) = 1 ∧
      ∀ (δ : Derivation k M M) i,
        δ (algebraMap F M (t i)) = algebraMap F M (b i) * δ (algebraMap F M u)) :
    ∃ t b, good t b ∧ ∀ p q : M, AlgebraicIndependent F ![p,q] →
      ∃ s : k, s ≠ 0 ∧
        let a := algebraMap F M ∘ t
        let v := frac a p q
        pair k v 1 ∧
        pair k (fun i => v i ^ 2 + algebraMap k M s) 3 ∧
        pair k (fun i => (a i+p)^2 + q) 2 := by
  obtain ⟨t,b,hg,he,ht⟩ := SignJet.choice good free (extra M) (proper M)
  obtain ⟨hi,hr,hu⟩ := data t b hg
  rw [at_jet] at he
  refine ⟨t,b,hg,fun p q hpq => ?_⟩
  have hh := triple hU hpq
  have ha := transfer t b hpq he
  obtain ⟨hz,⟨d,hd⟩,hc⟩ := actual hh (b := algebraMap F M ∘ b)
    (t := algebraMap F M ∘ t) hu ha
  obtain ⟨s,hs,hs₁,hs₂,hs₃,hs₄⟩ := row_one hm hz d hd
  obtain ⟨h5,h6⟩ := ht p q hpq
  have h₂ := row_two (t := algebraMap F M ∘ t) (b := algebraMap F M ∘ b)
    (p := p) (q := q) (u := algebraMap F M u) hm hi hh hu h5 h6
  refine ⟨s,hs,⟨?_,hz,?_,three hm hz d hd⟩,⟨hs₁,hs₂,hs₃,hs₄⟩,h₂⟩
  · intro i j heq
    exact hz (congrArg (fun z : M => z^2) heq)
  · unfold rank
    rw [hc]
    exact hr

end Septic.SignFraction

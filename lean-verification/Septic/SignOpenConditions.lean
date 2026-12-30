import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.Ring

/-! Записка 48, §8. Одновременная проверка миноров порядков пять
и шесть для строки II. Сначала p=q=0 только для проверки полиномов.
Используются одни и те же значения и скорости для обоих миноров. -/
namespace Septic.SignJet

variable {R S : Type} [CommRing R] [CommRing S]

def five (t b : Fin 7 → R) (p : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j =>
    let k : Fin 7 := Fin.castLE (by decide) i
    let y := t k + p
    if j.val = 0 then 1 else if j.val = 1 then y^2 else if j.val = 2 then y^4
    else if j.val = 3 then 2*y else 2*y*b k

def six (t b : Fin 7 → R) (p q : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    let k : Fin 7 := Fin.castLE (by decide) i
    let y := t k + p
    let v := y^2 + q
    if j.val = 0 then 1 else if j.val = 1 then v^2 else if j.val = 2 then v^4
    else if j.val = 3 then 4*y*v else if j.val = 4 then 2*v else 4*y*v*b k

def test (t b : Fin 7 → R) (p q : R) := (five t b p).det * (six t b p q).det

theorem map_test (φ : R →+* S) (t b : Fin 7 → R) (p q : R) :
    φ (test t b p q) = test (φ ∘ t) (φ ∘ b) (φ p) (φ q) := by
  unfold test
  rw [map_mul, RingHom.map_det, RingHom.map_det]
  have h₅ : φ.mapMatrix (five t b p) = five (φ ∘ t) (φ ∘ b) (φ p) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, five, Matrix.of_apply,
      Function.comp_apply]
    split_ifs <;> simp [map_ofNat]
  have h₆ : φ.mapMatrix (six t b p q) = six (φ ∘ t) (φ ∘ b) (φ p) (φ q) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, six, Matrix.of_apply,
      Function.comp_apply]
    split_ifs <;> simp [map_ofNat]
  rw [h₅, h₆]

def points (R : Type) [CommRing R] (i : Fin 7) : R := i.val + (1 : R)
def rates (R : Type) [CommRing R] (i : Fin 7) : R := if i.val = 0 then 1 else 0
def sample (R : Type) [CommRing R] := test (points R) (rates R) 0 0

theorem map_sample (φ : R →+* S) : φ (sample R) = sample S := by
  have ht : φ ∘ points R = points S := by funext i; simp [points]
  have hb : φ ∘ rates R = rates S := by
    funext i
    by_cases h : i.val = 0 <;> simp [rates, h]
  rw [sample, map_test, ht, hb, map_zero, sample]

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def invFive : Matrix (Fin 5) (Fin 5) (ZMod 11) :=
  Matrix.of ![![0,7,0,6,10], ![0,6,10,6,0], ![0,3,2,9,8], ![0,8,4,6,4], ![6,6,1,0,9]]

def invSix : Matrix (Fin 6) (Fin 6) (ZMod 11) :=
  Matrix.of ![![0,8,6,4,0,5], ![0,3,2,9,2,6], ![0,2,1,7,1,0],
    ![0,0,0,0,10,1], ![0,2,10,5,1,4], ![3,4,1,9,8,8]]

theorem five_inverse : invFive * five (points (ZMod 11)) (rates (ZMod 11)) 0 = 1 := by
  ext i j
  exact (show ∀ i j, (invFive * five (points (ZMod 11)) (rates (ZMod 11)) 0) i j =
    (1 : Matrix (Fin 5) (Fin 5) (ZMod 11)) i j by decide +kernel) i j

theorem six_inverse : invSix * six (points (ZMod 11)) (rates (ZMod 11)) 0 0 = 1 := by
  ext i j
  exact (show ∀ i j, (invSix * six (points (ZMod 11)) (rates (ZMod 11)) 0 0) i j =
    (1 : Matrix (Fin 6) (Fin 6) (ZMod 11)) i j by decide +kernel) i j

theorem simultaneous (M : Type) [Field M] [CharZero M] : sample M ≠ 0 := by
  have hs : sample (ZMod 11) ≠ 0 :=
    mul_ne_zero (Matrix.det_ne_zero_of_left_inverse five_inverse)
      (Matrix.det_ne_zero_of_left_inverse six_inverse)
  have hn : sample ℤ ≠ 0 := by
    intro hz
    exact hs (by rw [← map_sample (Int.castRingHom (ZMod 11)), hz, map_zero])
  rw [← map_sample (Int.castRingHom M)]
  exact (map_ne_zero_iff _ (Int.cast_injective (α := M))).mpr hn

end Septic.SignJet

/-! Записка 48, §8. Одно открытое условие для двух рангов строки II.
Сначала выбираются значения и производные в поле кривой.
После этого подходят все пары, независимые над этим полем. -/
namespace Septic.SignJet
open MvPolynomial

variable {F M : Type} [Field F] [Field M] [Algebra F M]
  {t b : Fin 7 → M} {p q : M}

noncomputable def condition (M : Type) [Field M] : MvPolynomial (Fin 7 ⊕ Fin 7) M :=
  test (X ∘ Sum.inl) (X ∘ Sum.inr) 0 0

theorem at_jet (t b : Fin 7 → M) :
    eval (Sum.elim t b) (condition M) = test t b 0 0 := by
  rw [condition, map_test, map_zero]
  congr 1 <;> funext i <;> simp

theorem proper (M : Type) [Field M] [CharZero M] : condition M ≠ 0 := by
  intro hz
  apply simultaneous M
  rw [sample, ← at_jet, hz, map_zero]

theorem transfer (u w : Fin 7 → F) (hi : AlgebraicIndependent F ![p,q])
    (hu : algebraMap F M ∘ u = t) (hw : algebraMap F M ∘ w = b)
    (ht : test t b 0 0 ≠ 0) : (five t b p).det ≠ 0 ∧ (six t b p q).det ≠ 0 := by
  let P : MvPolynomial (Fin 2) F := test (C ∘ u) (C ∘ w) (X 0) (X 1)
  have he : aeval ![p,q] P = test t b p q := by
    let φ := (aeval ![p,q] : MvPolynomial (Fin 2) F →ₐ[F] M).toRingHom
    change φ (test _ _ _ _) = _
    rw [map_test, ← hu, ← hw]
    simp [φ, Function.comp_def]
  have hf : eval ![(0 : F),0] P = test u w 0 0 := by
    unfold P
    rw [map_test]
    simp [Function.comp_def]
  have hn : test t b p q ≠ 0 := by
    intro hz
    have hh := hi.eq_zero_of_aeval_eq_zero P (he.trans hz)
    have h₀ : test u w 0 0 = 0 := hf.symm.trans (by rw [hh, map_zero])
    have hm := map_test (algebraMap F M) u w 0 0
    rw [hu, hw, h₀, map_zero] at hm
    exact ht hm.symm
  exact ⟨left_ne_zero_of_mul hn, right_ne_zero_of_mul hn⟩

/-- Условие может быть присоединено к любому другому непустому открытому
условию Q на тот же джет. Свойство good включает все требования к орбите. -/
theorem choice [CharZero M] (good : (Fin 7 → F) → (Fin 7 → F) → Prop)
    (free : ∀ P : MvPolynomial (Fin 7 ⊕ Fin 7) M, P ≠ 0 →
      ∃ u w, good u w ∧
        eval (Sum.elim (algebraMap F M ∘ u) (algebraMap F M ∘ w)) P ≠ 0)
    (Q : MvPolynomial (Fin 7 ⊕ Fin 7) M) (hQ : Q ≠ 0) :
    ∃ u w, good u w ∧
      eval (Sum.elim (algebraMap F M ∘ u) (algebraMap F M ∘ w)) Q ≠ 0 ∧
      ∀ p q : M, AlgebraicIndependent F ![p,q] →
        (five (algebraMap F M ∘ u) (algebraMap F M ∘ w) p).det ≠ 0 ∧
        (six (algebraMap F M ∘ u) (algebraMap F M ∘ w) p q).det ≠ 0 := by
  obtain ⟨u,w,hg,he⟩ := free (Q * condition M) (mul_ne_zero hQ (proper M))
  rw [map_mul, at_jet] at he
  exact ⟨u,w,hg,left_ne_zero_of_mul he,fun _ _ hi =>
    transfer u w hi rfl rfl (right_ne_zero_of_mul he)⟩

end Septic.SignJet

/-! Записка 48, §8. Сдвиг для строки I. Сохраняем непустое условие
на значения и первые производные после аффинной нормировки квадрата.
Константу выбираем в исходном бесконечном поле. -/
namespace Septic.SignShift
open MvPolynomial
variable {M : Type} [Field M] {ι : Type}

/-- Ненулевое в начале прямой полиномиальное условие остаётся
ненулевым при некотором ненулевом значении параметра из k. -/
theorem on_line (k : Type) [Field k] [Infinite k] [Algebra k M] (a b : ι → M)
    (P : MvPolynomial ι M) (hP : eval a P ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ eval (a + algebraMap k M c • b) P ≠ 0 := by
  let u (i : ι) : MvPolynomial Unit M := C (a i) + X () * C (b i)
  have he (v : Unit → M) : eval v (bind₁ u P) = eval (a + v () • b) P := by
    have hh : eval v (bind₁ u P) = eval (fun i => eval v (u i)) P :=
      eval₂Hom_bind₁ (RingHom.id _) _ _ _
    rw [hh]
    simp only [u, map_add, eval_C, map_mul, eval_X]
    rfl
  by_contra hn
  have hz : X () * bind₁ u P = 0 := by
    apply MvPolynomial.funext_set _ (fun _ => Set.infinite_range_of_injective
      (algebraMap k M).injective)
    intro v hv
    obtain ⟨c,hc⟩ := hv () (Set.mem_univ _)
    rw [map_mul, eval_X, he, ← hc, map_zero]
    by_cases h : c = 0
    · rw [h, map_zero, zero_mul]
    · have h' : eval (a + algebraMap k M c • b) P = 0 :=
        Classical.byContradiction fun h' => hn ⟨c,h,h'⟩
      rw [h', mul_zero]
  have hu : bind₁ u P = 0 := (mul_eq_zero.mp hz).resolve_left (X_ne_zero _)
  have hf := he (fun _ => 0)
  rw [hu, map_zero, zero_smul, add_zero] at hf
  exact hP hf.symm

abbrev Slots := Fin 7 ⊕ (Fin 3 × Fin 7)
def jet (v : Fin 7 → M) (d : Fin 3 → Fin 7 → M) : Slots → M :=
  Sum.elim v (fun z => d z.1 z.2)
def square (v : Fin 7 → M) (d : Fin 3 → Fin 7 → M) : Slots → M :=
  jet (fun i => v i ^ 2) (fun j i => 2 * v i * d j i)

def normalized (v : Fin 7 → M) (d : Fin 3 → Fin 7 → M) (s c : M) : Slots → M :=
  jet (fun i => c * ((v i + s)^2 - s^2))
    (fun j i => c * (2 * (v i + s) * d j i))

theorem normalization (v : Fin 7 → M) (d : Fin 3 → Fin 7 → M)
    {s c : M} (h : 2*c*s = 1) :
    normalized v d s c = jet v d + c • square v d := by
  funext z
  cases z with
  | inl i =>
    change c * ((v i + s)^2 - s^2) = v i + c * v i ^ 2
    calc
      _ = 2*c*s*v i + c * v i ^ 2 := by ring
      _ = _ := by rw [h, one_mul]
  | inr z =>
    change c * (2 * (v z.2 + s) * d z.1 z.2) =
      d z.1 z.2 + c * (2 * v z.2 * d z.1 z.2)
    calc
      _ = 2*c*s*d z.1 z.2 + c * (2 * v z.2 * d z.1 z.2) := by ring
      _ = _ := by rw [h, one_mul]

theorem choose_shift (k : Type) [Field k] [CharZero k] [Algebra k M]
    (v : Fin 7 → M) (d : Fin 3 → Fin 7 → M)
    (P : MvPolynomial Slots M) (hp : eval (jet v d) P ≠ 0) :
    ∃ s c : k, s ≠ 0 ∧ 2*c*s = 1 ∧
      eval (normalized v d (algebraMap k M s) (algebraMap k M c)) P ≠ 0 := by
  letI : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  obtain ⟨c,hc,he⟩ := on_line k (jet v d) (square v d) P hp
  have hn := mul_ne_zero (two_ne_zero : (2 : k) ≠ 0) hc
  have hi := mul_inv_cancel₀ hn
  refine ⟨(2*c)⁻¹,c,inv_ne_zero hn,hi,?_⟩
  have hh := congrArg (algebraMap k M) hi
  rw [map_mul, map_mul, map_ofNat, map_one] at hh
  rw [normalization v d hh]
  exact he

end Septic.SignShift

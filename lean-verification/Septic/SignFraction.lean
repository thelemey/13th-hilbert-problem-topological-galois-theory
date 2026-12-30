import Septic.SignShiftJacobian

/-! Записка 48, §8. Дополнительное открытое условие для строки III.
Общий множитель L очищает значения квадрата дроби и три столбца
скоростей. Вычисление в характеристике 23 служит только проверкой
ненулевого значения целочисленного полинома. -/

namespace Septic.SignFraction
open SignJet SignShift MvPolynomial
variable {R S : Type} [CommRing R] [CommRing S]

def scale (t : Fin 7 → R) (q : R) := ∏ i, (t i-q)^3

def rest (t : Fin 7 → R) (q : R) (i : Fin 7) :=
  ∏ j : Fin 7, if j = i then 1 else (t j-q)^3

def values (t : Fin 7 → R) (p q : R) (i : Fin 7) :=
  rest t q i * (t i-p)^2 * (t i-q)

def speeds (t b : Fin 7 → R) (p q : R) (j : Fin 3) (i : Fin 7) :=
  rest t q i * (if j.val = 0 then -(2*(t i-p)*(t i-q))
    else if j.val = 1 then 2*(t i-p)^2 else 2*(t i-p)*(p-q)*b i)

def slots (t b : Fin 7 → R) (p q : R) : Slots → R :=
  Sum.elim (values t p q) (fun z => speeds t b p q z.1 z.2)

def trial (t b : Fin 7 → R) (p q : R) :=
  scale t q * checkJet (slots t b p q)

theorem map_trial (φ : R →+* S) (t b : Fin 7 → R) (p q : R) :
    φ (trial t b p q) = trial (φ ∘ t) (φ ∘ b) (φ p) (φ q) := by
  have he : φ ∘ slots t b p q = slots (φ ∘ t) (φ ∘ b) (φ p) (φ q) := by
    funext z
    cases z with
    | inl i => simp [slots,values,rest,map_prod,apply_ite φ]
    | inr z =>
      simp only [Function.comp_apply,slots,Sum.elim_inr,speeds]
      split_ifs <;> simp [rest,map_prod,apply_ite φ,map_ofNat]
  unfold trial
  rw [map_mul,map_check,he]
  simp [scale,map_prod]

def exampleValue (R : Type) [CommRing R] := trial (points R) (rates R) 0 (-1)

theorem map_example (φ : R →+* S) : φ (exampleValue R) = exampleValue S := by
  rw [exampleValue,exampleValue,map_trial]
  have hx : φ ∘ points R = points S := by funext i; simp [points]
  have hb : φ ∘ rates R = rates S := by funext i; simp [rates,apply_ite φ]
  rw [hx,hb,map_zero,map_neg,map_one]

theorem split_scale {M : Type} [CommRing M] (t : Fin 7 → M) (q : M) (i : Fin 7) :
    scale t q = rest t q i * (t i-q)^3 := by
  let f := fun j : Fin 7 => if j = i then (t i-q)^3 else 1
  have he : (∏ j, f j) = (t i-q)^3 := by simp [f]
  rw [← he,rest,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i <;> simp [h,f]

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

abbrev F23 := ZMod 23
def xx : Fin 7 → F23 := ![6,3,2,8,9,12,4]
def dd : Fin 3 → Fin 7 → F23 :=
  ![![11,20,14,19,1,19,12],![6,2,1,17,3,10,1],![6,0,0,0,0,0,0]]

theorem scale23 : scale (points F23) (-1) = 1 := by
  simp only [scale,Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty]
  decide +kernel

theorem denom23 (i : Fin 7) :
    rest (points F23) (-1) i * (points F23 i - (-1))^3 = 1 :=
  (split_scale (points F23) (-1) i).symm.trans scale23

theorem clean23 (i : Fin 7) (a b : F23)
    (h : a = b * (points F23 i - (-1))^3) :
    rest (points F23) (-1) i * a = b := by
  rw [h, mul_left_comm,denom23,mul_one]

theorem x23 : values (points F23) 0 (-1) = xx := by
  funext i
  rw [values, mul_assoc]
  apply clean23
  exact (by decide +kernel : ∀ j, (points F23 j - 0)^2 * (points F23 j - (-1)) =
    xx j * (points F23 j - (-1))^3) i

theorem d23 : speeds (points F23) (rates F23) 0 (-1) = dd := by
  funext j i
  unfold speeds
  apply clean23
  exact (by decide +kernel : ∀ (a : Fin 3) (b : Fin 7),
    (if a.val = 0 then -(2*(points F23 b-0)*(points F23 b-(-1)))
     else if a.val = 1 then 2*(points F23 b-0)^2
     else 2*(points F23 b-0)*(0-(-1))*rates F23 b) =
      dd a b * (points F23 b-(-1))^3) j i

theorem inj23 : Function.Injective xx := by
  intro i j
  exact (by decide +kernel : ∀ a b, xx a = xx b → a = b) i j

theorem jac23 : reduced3 xx dd = !![22,2,19;9,10,22;1,10,11] := by
  ext i j
  exact (by decide +kernel : ∀ a b, reduced3 xx dd a b =
    (!![22,2,19;9,10,22;1,10,11] : Matrix (Fin 3) (Fin 3) F23) a b) i j

theorem jet23 : checkJet (jet xx dd) ≠ 0 := by
  apply (check_ne xx dd).mpr
  refine ⟨inj23,?_⟩
  rw [jac23,Matrix.det_fin_three]
  decide +kernel

theorem mod23 : exampleValue F23 ≠ 0 := by
  change scale (points F23) (-1) * checkJet
    (jet (values (points F23) 0 (-1)) (speeds (points F23) (rates F23) 0 (-1))) ≠ 0
  rw [scale23,one_mul,x23,d23]
  exact jet23

theorem example_ne (M : Type) [Field M] [CharZero M] : exampleValue M ≠ 0 := by
  have hn : exampleValue ℤ ≠ 0 := by
    intro hz
    exact mod23 (by rw [← map_example (Int.castRingHom (ZMod 23)),hz,map_zero])
  rw [← map_example (Int.castRingHom M)]
  exact (map_ne_zero_iff _ (Int.cast_injective (α := M))).mpr hn

noncomputable def extra (M : Type) [Field M] : MvPolynomial (Fin 7 ⊕ Fin 7) M :=
  trial (X ∘ Sum.inl) (X ∘ Sum.inr) 0 (-1)

variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem at_jet (t b : Fin 7 → M) :
    eval (Sum.elim t b) (extra M) = trial t b 0 (-1) := by
  rw [extra,map_trial,map_zero,map_neg,map_one]
  congr 1 <;> funext i <;> simp

theorem proper (M : Type) [Field M] [CharZero M] : extra M ≠ 0 := by
  intro hz
  apply example_ne M
  rw [exampleValue, ← at_jet, hz, map_zero]

theorem transfer (u w : Fin 7 → F) {p q : M} (hi : AlgebraicIndependent F ![p,q])
    (ht : trial (algebraMap F M ∘ u) (algebraMap F M ∘ w) 0 (-1) ≠ 0) :
    trial (algebraMap F M ∘ u) (algebraMap F M ∘ w) p q ≠ 0 := by
  let P : MvPolynomial (Fin 2) F := trial (C ∘ u) (C ∘ w) (X 0) (X 1)
  have he : aeval ![p,q] P = trial (algebraMap F M ∘ u) (algebraMap F M ∘ w) p q := by
    let φ := (aeval ![p,q] : MvPolynomial (Fin 2) F →ₐ[F] M).toRingHom
    change φ (trial _ _ _ _) = _
    rw [map_trial]
    simp [φ, Function.comp_def]
  have hf : eval ![(0 : F),-1] P = trial u w 0 (-1) := by
    unfold P
    rw [map_trial]
    simp [Function.comp_def]
  intro hz
  have hh := hi.eq_zero_of_aeval_eq_zero P (he.trans hz)
  have h₀ : trial u w 0 (-1) = 0 := hf.symm.trans (by rw [hh,map_zero])
  have hm := map_trial (algebraMap F M) u w 0 (-1)
  rw [h₀,map_zero,map_neg,map_one] at hm
  exact ht hm.symm

end Septic.SignFraction

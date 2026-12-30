import Septic.SignCrossCriterion

/-! Записка 48, §8. Одним сдвигом сохраняем различие меток
и ненулевой якобиан трёх двойных отношений при возведении в квадрат.
Скорости в формулировке преобразуются по правилу цепочки. -/

namespace Septic.SignShift
open MvPolynomial SignJet

variable {R S : Type} [CommRing R] [CommRing S]

def sep (x : Fin 7 → R) :=
  ∏ i : Fin 7, ∏ j : Fin 7, if i = j then 1 else x i - x j

def checkJet (z : Slots → R) :=
  let x := fun i => z (.inl i)
  let d := fun j i => z (.inr (j,i))
  sep x * (reduced3 x d).det

theorem map_check (φ : R →+* S) (z : Slots → R) :
    φ (checkJet z) = checkJet (φ ∘ z) := by
  unfold checkJet
  dsimp only
  rw [map_mul, RingHom.map_det]
  congr 1
  · simp [sep, map_prod, apply_ite φ]
  · congr 1
    ext i j
    simp [reduced3,slope]

variable {K : Type} [Field K]

theorem sep_ne (x : Fin 7 → K) : sep x ≠ 0 ↔ Function.Injective x := by
  simp only [sep, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h i j he
    by_contra hn
    exact h i j (by rw [if_neg hn,he,sub_self])
  · intro h i j
    split
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (h.ne ‹i ≠ j›)

theorem check_ne (x : Fin 7 → K) (d : Fin 3 → Fin 7 → K) :
    checkJet (jet x d) ≠ 0 ↔ Function.Injective x ∧ (reduced3 x d).det ≠ 0 := by
  change sep x * (reduced3 x d).det ≠ 0 ↔ _
  rw [mul_ne_zero_iff, sep_ne]

theorem eval_check (z : Slots → K) :
    eval z (checkJet (X : Slots → MvPolynomial Slots K)) = checkJet z := by
  rw [map_check]
  simp [Function.comp_def]

theorem affine (v : Fin 7 → K) (d : Fin 3 → Fin 7 → K) (c a : K) :
    reduced3 (fun i => c * (v i - a)) (fun j i => c * d j i) =
      (c^4) • reduced3 v d := by
  ext i j
  simp only [reduced3,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,slope]
  ring

theorem shift_square (k : Type) [Field k] [CharZero k] [Algebra k K]
    (x : Fin 7 → K) (d : Fin 3 → Fin 7 → K)
    (hi : Function.Injective x) (hd : (reduced3 x d).det ≠ 0) :
    ∃ s : k, s ≠ 0 ∧
      let v := fun i => x i + algebraMap k K s
      Function.Injective v ∧ (reduced3 v d).det ≠ 0 ∧
      Function.Injective (fun i => v i ^ 2) ∧
      (reduced3 (fun i => v i ^ 2) (fun j i => 2 * v i * d j i)).det ≠ 0 := by
  have hp := (check_ne x d).mpr ⟨hi,hd⟩
  rw [← eval_check] at hp
  obtain ⟨s,c,hs,_,hc⟩ := choose_shift k x d _ hp
  rw [eval_check] at hc
  let a := algebraMap k K s
  let b := algebraMap k K c
  let v := fun i => x i + a
  let y := fun i => v i ^ 2
  let e := fun j i => 2 * v i * d j i
  change checkJet (jet (fun i => b * (y i - a^2)) (fun j i => b * e j i)) ≠ 0 at hc
  rw [check_ne, affine, Matrix.det_smul] at hc
  refine ⟨s,hs,fun i j he => hi (add_right_cancel he),?_,?_,right_ne_zero_of_mul hc.2⟩
  · have eq : reduced3 v d = reduced3 x d := by
      ext i j
      simp only [reduced3,Matrix.of_apply,slope,v]
      ring
    exact eq.symm ▸ hd
  · intro i j he
    apply hc.1
    change y i = y j at he
    exact congrArg (fun z => b * (z - a^2)) he

end Septic.SignShift

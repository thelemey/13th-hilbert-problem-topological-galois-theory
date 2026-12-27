import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Записка 40, §2. Высота идеала начала координат.
Обнуляя по одной переменной, получаем строгую цепочку простых идеалов. -/
namespace Septic
open MvPolynomial

variable (k : Type) [Field k] (n : ℕ)

noncomputable def cutVars (r : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun i => if i.val < r then 0 else X i

theorem cutVars_X (r : ℕ) (i : Fin n) :
    cutVars k n r (X i) = if i.val < r then 0 else X i :=
  aeval_X _ _

theorem cutVars_strict {r : ℕ} (hr : r < n) :
    RingHom.ker (cutVars k n r) < RingHom.ker (cutVars k n (r+1)) := by
  have hh : (cutVars k n (r+1)).comp (cutVars k n r) = cutVars k n (r+1) := by
    ext i
    by_cases h : i.val < r
    · simp [cutVars_X,h,Nat.lt_succ_of_lt h]
    · simp [cutVars_X,h]
  constructor
  · intro p hp
    have he := DFunLike.congr_fun hh p
    rw [AlgHom.comp_apply,RingHom.mem_ker.mp hp,map_zero] at he
    exact RingHom.mem_ker.mpr he.symm
  · intro h
    let i : Fin n := ⟨r,hr⟩
    have hi : X i ∈ RingHom.ker (cutVars k n (r+1)) := by
      simp [RingHom.mem_ker,cutVars_X,i]
    have hx := RingHom.mem_ker.mp (h hi)
    simp [cutVars_X,i,X_ne_zero] at hx

theorem cutVars_height {r : ℕ} (hr : r ≤ n) :
    (r : ℕ∞) ≤ (RingHom.ker (cutVars k n r)).height := by
  induction r with
  | zero => simp
  | succ r ih =>
    letI := RingHom.ker_isPrime (cutVars k n r)
    have h := Ideal.height_strict_mono_of_is_prime (cutVars_strict k n hr)
    rw [Nat.cast_succ]
    exact (add_le_add_right (ih (Nat.le_of_succ_le hr)) 1).trans
      ((ENat.add_one_le_iff (Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance))).mpr h)

theorem origin_height :
    (n : ℕ∞) ≤ (vanishingIdeal k ({0} : Set (Fin n → k))).height := by
  refine (cutVars_height k n le_rfl).trans (Ideal.height_mono ?_)
  intro p hp
  have hh : (aeval (0 : Fin n → k)).comp (cutVars k n n) = aeval (0 : Fin n → k) := by
    ext i
    simp [cutVars_X,i.isLt]
  have he := DFunLike.congr_fun hh p
  rw [AlgHom.comp_apply,RingHom.mem_ker.mp hp,map_zero] at he
  exact (mem_vanishingIdeal_singleton_iff _ _).mpr he.symm

end Septic

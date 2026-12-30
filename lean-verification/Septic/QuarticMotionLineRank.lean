import Septic.QuarticMotionLine
import Septic.MotionsTheoremOne

/-! Записка 62. §4. Ранг устойчивой прямой и нижняя оценка ранга нормированных значений. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable {Y Z p' : Label → M} {r : constants D →+* Resid V}

open IntermediateField
open scoped IntermediateField

theorem Stable.rank_le (hs : Stable D Y Z) (h₀ : Y 0 = 0) (h₁ : Y 1 = 1)
    (hy : ∀ l, D (Y l) = 0) (hz : Diagonals D Z) : Motions.rank k Y ≤ 1 := by
  obtain ⟨e,he⟩ := hs.generator h₀ h₁ hy hz
  have hh : adjoin k (Set.range Y) ≤ k⟮Y e⟯ := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨l,rfl⟩
    exact he l
  have ht := trdeg_le_of_injective (inclusion hh) (inclusion hh).injective
  have hu : Algebra.trdeg k k⟮Y e⟯ ≤ 1 := by
    have heq : Set.range (fun _ : Unit => Y e) = {Y e} := by
      ext t
      simp
    have hu := trdeg_generators k (fun _ : Unit => Y e)
    rw [heq] at hu
    simpa using hu
  have heq := ht.trans hu
  rw [← cast_rank] at heq
  exact_mod_cast heq

theorem not_stable [CharZero M] (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : P.natDegree = 4) (hj : values x P 1 ≠ values x P 0)
    (hy : ∀ l, D (normed (values x P) 0 1 l) = 0) (hz : Diagonals D Z) :
    ¬ Stable D (normed (values x P) 0 1) Z := by
  intro hs
  have h₀ : normed (values x P) 0 1 0 = 0 := by simp [normed]
  have h₁ : normed (values x P) 0 1 1 = 1 := div_self (sub_ne_zero.mpr hj)
  have hu := hs.rank_le h₀ h₁ hy hz
  have hl := (hf.theorem_one hx.inj (hamilton_roots hx) (by omega) hj).1
  rw [hd,affRank] at hl
  exact (by decide : ¬ min 3 (7-1-4) ≤ 1) (hl.trans hu)

end Septic.QuarticMotion

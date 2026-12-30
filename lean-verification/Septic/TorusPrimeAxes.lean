import Septic.TorusPrimeDiagonalCost
import Septic.TorusAxesCost

/-! Записка 57. §4. Перенос нижней границы от диагональных координат к произвольной конечной замене базы. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p : ℕ} {W : Weight n} (ξ : RootCharacter k p)

open Descent

def PrimeAxes (W : Weight n) (r : ℕ) : Prop :=
  ∀ (M : Type) [Field M] [Algebra k M] [CharZero M] (z : Fin n → M)
    [IsGalois (W.base k z) M], AlgebraicIndependent k z →
    ∃ (y : Fin n → M) (s : Fin r → Fin n), generated k y = generated k z ∧
      PrimeDiagonal ξ (W.base k z) y s

variable {ξ} [Fact p.Prime] [CharZero Ω] [IsAlgClosed k]

theorem PrimeAxes.normal (h : PrimeAxes ξ W r) (ha : AlgebraicIndependent k x) (hK : K = W.base k x)
    (hd : FiniteDimensional K Ω) (hg : IsGalois K Ω)
    (he : K ≤ E) (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    p ^ (r-u.sum) ∣ extensionDegree K E := by
  subst K
  obtain ⟨y,s,hg',hu⟩ := h Ω x ha
  have hi : AlgebraicIndependent k y := HasseWitt.independent_generators ha fun i =>
    (show generated k x ≤ generated k y from hg'.ge) (inside k x i).property
  refine prime_diagonal_cost ξ he hr hi ((W.base_le k x).trans hg'.ge) ?_ hu
  intro τ i
  exact W.image_mem τ hf _ (hg'.le (inside k y (s i)).property)

theorem PrimeAxes.closed (h : PrimeAxes ξ W r) [IsAlgClosed Ω] (ha : AlgebraicIndependent k x)
    (he : W.base k x ≤ E) (hd : 0 < extensionDegree (W.base k x) E)
    (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    p ^ (r-u.sum) ∣ extensionDegree (W.base k x) E := by
  have ht : 0 < extensionDegree (W.base k x) F := by
    rw [← degree_mul he hr.le]
    exact Nat.mul_pos hd hr.degree
  obtain ⟨M,hl,hm,hg⟩ := finite_hull (he.trans hr.le) ht
  let X (i) : M := ⟨x i,hl (hf i)⟩
  have ha' : AlgebraicIndependent k X := AlgebraicIndependent.of_comp M.val ha
  have hh : restrict ((he.trans hr.le).trans hl) = W.base k X := by
    apply lift_injective M
    rw [lift_restrict]
    change W.base k x = (W.base k X).map M.val
    rw [W.base_map]
    rfl
  rw [← degree_within he (hr.le.trans hl)]
  refine h.normal ha' hh hm hg ?_ (hr.within hl)
    (fun i => (mem_restrict hl _).mpr (hf i))
  exact fun a h => (mem_restrict _ _).mpr (he ((mem_restrict _ _).mp h))

theorem PrimeAxes.degree (h : PrimeAxes ξ W r) (ha : AlgebraicIndependent k x)
    (he : W.base k x ≤ E) (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    p ^ (r-u.sum) ∣ extensionDegree (W.base k x) E := by
  by_cases hd : extensionDegree (W.base k x) E = 0
  · rw [hd];exact dvd_zero _
  let M := AlgebraicClosure Ω
  let j := IsScalarTower.toAlgHom k Ω M
  have ha' := (j.algebraicIndependent_iff j.injective).mpr ha
  have hl := map_mono j he
  have hh := Monodromy.degree_map he j
  rw [W.base_map] at hl hh
  rw [← hh]
  exact h.closed ha' hl (by rw [hh];exact Nat.pos_of_ne_zero hd)
    (hr.map j) (fun i => ⟨_,hf i,rfl⟩)

end Septic.Torus

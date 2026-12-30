import Septic.MotionsReturnRank
import Septic.MotionsLift

/-! Записка 61. §6. Достижение нижней границы в любой конечной точке с нужной верхней оценкой. -/
namespace Septic.Motions
open IntermediateField Polynomial
open scoped Classical IntermediateField
variable {k E D H : Type} [Field k] [Field E] [Field D] [Group H]
    [Algebra k E] [Algebra E D] [Algebra k D] [IsScalarTower k E D]
    {n d m : ℕ} {x : Fin n → E} {u : Fin d → D} {f : E[X]}
    {τ : H →* (D ≃ₐ[k] D)}

theorem Family.sharp_point [CharZero D] [FiniteDimensional E D]
    (h : Family k n m f) (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hl : d+1 < n) (hr : n-1-(d+1) ≤ m)
    (hu : let y := combination (powerPlane d x) (Fin.cons 1 u)
      ∀ a b, y b ≠ y a → d + affRank k y a b ≤ n-2) :
    let Q := planePoly (Fin.cons 1 u)
    let y := values (algebraMap E D ∘ x) Q
    Varies y ∧ ∀ a b, y b ≠ y a → affRank k y a b = n-1-(d+1) := by
  intro Q y
  have he : y = combination (powerPlane d x) (Fin.cons 1 u) := planePoly_values _ _
  have hn : (Fin.cons 1 u : Fin (d+1) → D) ≠ 0 := by
    intro hz
    simpa using congrFun hz 0
  refine ⟨he.symm ▸ (powerPlane_independent hi hl).varies hn,fun a b hb => ?_⟩
  have hx' (j : Fin n) : eval ((algebraMap E D ∘ x) j) (f.map (algebraMap E D)) = 0 := by
    rw [Function.comp_apply,eval_map,eval₂_at_apply,hx,map_zero]
  have hd : Q.natDegree = d+1 := (planePoly_monic u).2.1
  have hw : min m (n-1-Q.natDegree) ≤ affRank k y a b :=
    ((h.lift (A:=D)).theorem_one ((algebraMap E D).injective.comp hi) hx'
      (P:=Q) (by omega) hb).1
  rw [hd,min_eq_right hr] at hw
  have ht : d + affRank k y a b ≤ n-2 := by
    rw [he] at hb ⊢
    exact hu a b hb
  omega

theorem planePoly_fixed (ht : ∀ s j, τ s (u j) = u j) (s : H) :
    (planePoly (Fin.cons 1 u)).map (τ s).toRingEquiv.toRingHom =
      planePoly (Fin.cons 1 u) := by
  ext j
  rw [coeff_map]
  change τ s _ = _
  rw [planePoly,finset_sum_coeff,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [coeff_monomial]
  split
  · cases l using Fin.cases <;> simp [ht]
  exact map_zero _

end Septic.Motions

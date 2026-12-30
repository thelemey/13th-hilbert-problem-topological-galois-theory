import Septic.MotionsDominance
import Septic.MotionsSubstitutionField
import Septic.MotionsShrink

/-! Записка 61. §6. Доминантность на общей точке монической карты с произвольным окружающим полем. -/
namespace Septic.Motions
open Finset Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e m : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))} {f : L[X]}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
    {x : Fin n → L} {z : Fin d → M} {l b : Fin n} {p : T}

theorem map_combination {N : Type} [Field N] [Algebra L N] (a : N →ₐ[L] M)
    (U : Fin (d+1) → Fin n → L) (u : Fin d → N) :
    a ∘ combination U (Fin.cons 1 u) = combination U (Fin.cons 1 (a ∘ u)) := by
  funext t
  simp only [Function.comp_apply,combination,map_sum,map_smul]
  apply sum_congr rfl
  intro j _
  cases j using Fin.cases <;> simp

set_option maxHeartbeats 600000 in
theorem Family.power_dimension [CharZero M] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hl : d+1 < n) (hr : n-1-(d+1) ≤ m) (hz : AlgebraicIndependent L z)
    (hj : combination (powerPlane d x) (Fin.cons 1 z) b ≠
      combination (powerPlane d x) (Fin.cons 1 z) l) :
    affRank k (combination (powerPlane d x) (Fin.cons 1 z)) l b = n-2 := by
  let E := adjoin L (Set.range z)
  let u (j : Fin d) : E := ⟨z j,subset_adjoin L _ (Set.mem_range_self j)⟩
  let P := planePoly (Fin.cons 1 u)
  have he : E.val ∘ values (algebraMap L E ∘ x) P =
      combination (powerPlane d x) (Fin.cons 1 z) := by
    unfold P
    rw [planePoly_values,map_combination]
    rfl
  have hn : values (algebraMap L E ∘ x) P b ≠ values (algebraMap L E ∘ x) P l := by
    rw [← he] at hj
    exact fun e => hj (congrArg E.val e)
  have hg : adjoin L (Set.range P.coeff) = ⊤ := by
    unfold P
    rw [planePoly_field]
    apply IntermediateField.map_injective E.val
    rw [adjoin_map,← Set.range_comp,show E.val ∘ u = z from rfl]
    change E = _
    ext w
    exact ⟨fun hw => ⟨⟨w,hw⟩,True.intro,rfl⟩,by rintro ⟨a,_,rfl⟩;exact a.property⟩
  obtain ⟨hm,hd,hc⟩ := planePoly_monic u
  change P.natDegree = d+1 at hd
  have ht : Algebra.trdeg L E = (↑(P.natDegree-1) : Cardinal) := by
    rw [independent_trdeg hz,hd,mk_fin,Nat.add_sub_cancel]
  rw [← he]
  exact (mapped_chart (E.val.restrictScalars k) _ l b).trans
    (h.dominance (P:=P) hi hx (by omega) (by omega) (by omega) hm hc hn hg ht).1

end Septic.Motions

import Septic.MotionsMatrixRankDrop
import Septic.MotionsQuotientField
import Septic.MotionsQuotientCuts
import Septic.MotionsDominance

/-! Записка 61. §6. Верхняя оценка аффинного ранга полного прообраза через число гиперплоскостей. -/
namespace Septic.Motions
open Finset Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e m : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))} {f : L[X]}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
    {x : Fin n → L} {z : Fin d → M} {l b : Fin n} {p : T}

theorem QuotientModel.cut_rank [Infinite k] [CharZero M] [IsAlgClosed M]
    (h : QuotientModel G i e T B) (ha : AlgebraicIndependent k A)
    {y : Fin n → M} (hy : y b ≠ y l)
    (hc : ∀ j, ∑ q : T, A (j,q)*orbitValues T y q = 0) :
    d + affRank (cutBase k A) y l b ≤ n-2 := by
  obtain ⟨p,hp⟩ := h.system.base_free (show Varies y from ⟨l,b,hy⟩)
  obtain ⟨S,hs⟩ := orbit_coordinates k G i
  obtain ⟨q,hq⟩ := hs.base_free (show Varies y from ⟨l,b,hy⟩)
  have he : orbitField y p ≤ adjoin k (Set.range (normed y l b)) := by
    rw [h.field_eq hs ⟨l,b,hy⟩ hp hq]
    exact hs.field_le hy q
  have hh := matrix_rank_drop (y:=normed y l b) hp hc
    (fun j => he (subset_adjoin k _ (Set.mem_range_self j))) ha
  rw [Fintype.card_fin] at hh
  exact hh.trans (chart_bound k hy)

theorem QuotientModel.plane_rank [Infinite k] [CharZero M] [IsAlgClosed M]
    (h : QuotientModel G i e T B) (ha : AlgebraicIndependent L A)
    {v : Fin (d+1) → M} (hc : PlaneCut U A v)
    (hy : combination U v b ≠ combination U v l) :
    d + affRank (cutBase k A) (combination U v) l b ≤ n-2 :=
  h.cut_rank (ha.restrictScalars (algebraMap k L).injective) hy hc

end Septic.Motions

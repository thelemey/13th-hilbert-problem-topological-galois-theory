import Septic.CostPlaneSymmetry
import Septic.CostPlaneResidues
import Septic.CostSymmetricPlace

/-! Записка 60. §4. Каждая перестановка специальных координат даёт отдельное решение над алгебраическим замыканием. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra k M]

theorem plane_lower_closed [IsAlgClosed M] [IsGalois (matrixBase k A) M]
    (hi : AlgebraicIndependent k A) (e : Fin m ⊕ Fin r ≃ Fin n) (hr : 0 < r) :
    Nonempty (Equiv.Perm (Fin m) ↪ PlanePoints A) := by
  let a : Fin r := ⟨0,hr⟩
  obtain ⟨V,j,hj,hA,hp⟩ := symmetric_place hi (specialPlane k e) (e (.inr a),0)
  letI : CharZero (Resid V) := by
    constructor
    intro u v huv
    apply Nat.cast_injective (R:=k)
    apply j.injective
    simpa only [map_natCast] using huv
  have ha (u) : Reduces V (A u) (specialPlane (Resid V) e u) := by
    simpa [specialPlane,apply_ite j] using hA u
  obtain ⟨t,ht⟩ := plane_sol_exists ha
  obtain ⟨w,hw,htw⟩ := ht.reduce ha
  obtain ⟨b,hb,hb'⟩ := special_constants j hw hr
  have hh (p : Equiv.Perm (Fin m)) :
      ∃ s : PlanePoints A, ∀ i : Fin m, Reduces V (s.val (p i).succ) (j (b i)) := by
    obtain ⟨σ,hσ,hσ'⟩ := hp (entryPerm e p) (special_fixed k e p) (entry_fixed e p a)
    obtain ⟨s,hs,hs'⟩ := ht.move hσ
    refine ⟨⟨s,hs⟩,fun i => ?_⟩
    change Reduces V (s (p i).succ) _
    rw [hs']
    apply mapped_residue hj hσ'
    rw [← hb']
    exact htw _
  choose f hf using hh
  exact ⟨⟨f,distinct_permutations hb f hf⟩⟩

end Septic.Cost

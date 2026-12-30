import Septic.CostConeAction

/-! Записка 60. §4. Координатная плоскость коэффициентов и её простой идеал. -/
namespace Septic.Cost
open MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ}

noncomputable def dropHead (k : Type) [Field k] (m r : ℕ) :
    RootRing k (m+r) →ₐ[k] RootRing k r :=
  aeval (Fin.addCases (fun _ => 0) (fun i => X i))

theorem drop_left (k : Type) [Field k] (r : ℕ) (i : Fin m) :
    dropHead k m r (X (i.castAdd r)) = 0 := by
  rw [dropHead,aeval_X,Fin.addCases_left]

theorem drop_right (k : Type) [Field k] (m : ℕ) (i : Fin r) :
    dropHead k m r (X (i.natAdd m)) = X i := by
  rw [dropHead,aeval_X,Fin.addCases_right]

theorem drop_rename (m : ℕ) (p : RootRing k r) :
    dropHead k m r (rename (Fin.natAdd m) p) = p := by
  have he : (dropHead k m r).comp (rename (Fin.natAdd m)) = AlgHom.id k (RootRing k r) := by
    ext i
    rw [AlgHom.comp_apply,rename_X,drop_right];rfl
  exact DFunLike.congr_fun he p

theorem drop_kernel (k : Type) [Field k] (m r : ℕ) :
    RingHom.ker (dropHead k m r) =
      Ideal.span (Set.range fun i : Fin m => (X (i.castAdd r) : RootRing k (m+r))) := by
  let I := Ideal.span (Set.range fun i : Fin m => (X (i.castAdd r) : RootRing k (m+r)))
  let q := Ideal.Quotient.mkₐ k I
  have he : q = (q.comp (rename (Fin.natAdd m))).comp (dropHead k m r) := by
    ext i
    cases i using Fin.addCases with
    | left i =>
      rw [AlgHom.comp_apply,drop_left,map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    | right i => rw [AlgHom.comp_apply,drop_right,AlgHom.comp_apply,rename_X]
  apply le_antisymm
  · intro p hp
    change dropHead k m r p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [he,AlgHom.comp_apply,hp,map_zero]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact drop_left k r i

end Septic.Cost

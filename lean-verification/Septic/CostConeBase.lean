import Septic.CostConeIdeal

/-! Записка 60. §4. Морфизм конуса к последним коэффициентам и инъективность на каждой компоненте. -/
namespace Septic.Cost
open MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ}
variable {P : Ideal (RootRing k (m+r))}

noncomputable def lastCoeffs (P : Ideal (RootRing k (m+r))) : Fin r → (RootRing k (m+r) ⧸ P) :=
  fun i => Ideal.Quotient.mk P (esymm (Fin (m+r)) k (m+i.val+1))

noncomputable def tailMap (P : Ideal (RootRing k (m+r))) :
    RootRing k r →ₐ[k] (RootRing k (m+r) ⧸ P) :=
  aeval (lastCoeffs (m:=m) (r:=r) P)

theorem tail_formula (P : Ideal (RootRing k (m+r))) (p : RootRing k r) :
    tailMap P p = Ideal.Quotient.mk P (vieta k (m+r) (rename (Fin.natAdd m) p)).val := by
  let e := (SymRing k (m+r)).val.comp (vieta k (m+r)).toAlgHom
  have he : tailMap P = (Ideal.Quotient.mkₐ k P).comp (e.comp (rename (Fin.natAdd m))) := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,rename_X]
    change aeval (lastCoeffs P) (X i) = Ideal.Quotient.mk P (vieta k (m+r) (X (i.natAdd m))).val
    rw [aeval_X,vieta_X]
    rfl
  exact DFunLike.congr_fun he p

theorem tail_injective (hp : P ∈ (coneIdeal k m r).minimalPrimes) :
    Function.Injective (tailMap P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p h
  rw [tail_formula] at h
  have ht : vieta k (m+r) (rename (Fin.natAdd m) p) ∈ P.under (SymRing k (m+r)) :=
    (Ideal.Quotient.eq_zero_iff_mem (I:=P)).mp h
  rw [cone_dominates hp,RingHom.mem_ker,coefficient_vieta,drop_rename] at ht
  exact ht

theorem tail_covers (hp : coneIdeal k m r ≤ P) (a : SymRing k (m+r)) :
    tailMap P (coefficientCut k m r a) = algebraMap (SymRing k (m+r)) (_ ⧸ P) a := by
  rw [tail_formula]
  let b := vieta k (m+r) (rename (Fin.natAdd m) (coefficientCut k m r a))
  have he : b - a ∈ RingHom.ker (coefficientCut k m r) := by
    rw [RingHom.mem_ker,map_sub]
    unfold b
    rw [coefficient_vieta,drop_rename,sub_self]
  rw [cone_extended] at hp
  have ht : b.val - a.val ∈ P := (Ideal.map_le_iff_le_comap.mp hp) he
  have hh := Ideal.Quotient.eq_zero_iff_mem.mpr ht
  rw [map_sub,sub_eq_zero] at hh
  exact hh

end Septic.Cost

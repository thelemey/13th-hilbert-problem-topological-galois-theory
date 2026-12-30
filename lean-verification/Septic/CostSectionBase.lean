import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Записка 60. §4. Замена основного поля в координатной алгебре конечной системы уравнений. -/
namespace Septic.Cost
open MvPolynomial
open scoped Classical TensorProduct QuotientGroup
variable {F M I : Type} [Field F] [Field M] [Algebra F M]
    {J : Ideal (MvPolynomial I F)} {K : Ideal (MvPolynomial I M)}

noncomputable def polyBase (h : Ideal.map (MvPolynomial.map (algebraMap F M)) J = K) :
    (M ⊗[F] (MvPolynomial I F ⧸ J)) ≃ₐ[M] (MvPolynomial I M ⧸ K) := by
  let e := algebraTensorAlgEquiv (σ:=I) F M
  let m := MvPolynomial.map (σ:=I) (algebraMap F M)
  let a := (Ideal.Quotient.mkₐ F K).comp (MvPolynomial.mapAlgHom (Algebra.ofId F M))
  have ha (p) (hp : p ∈ J) : a p = 0 := by
    change Ideal.Quotient.mk K (m p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,← h]
    exact Ideal.mem_map_of_mem _ hp
  let f := Algebra.TensorProduct.lift (Algebra.ofId M (MvPolynomial I M ⧸ K))
    (Ideal.Quotient.liftₐ J a ha) (fun _ _ => Commute.all _ _)
  let b := (Algebra.TensorProduct.map (AlgHom.id M M)
    (Ideal.Quotient.mkₐ F J)).comp e.symm.toAlgHom
  have hb (p : MvPolynomial I F) : b (m p) = (1:M) ⊗ₜ[F] Ideal.Quotient.mk J p := by
    simp [b,e,m,algebraTensorAlgEquiv_symm_map]
  have hk : K ≤ RingHom.ker b := by
    rw [← h,Ideal.map_le_iff_le_comap]
    intro p hp
    change b (m p) = 0
    rw [hb,Ideal.Quotient.eq_zero_iff_mem.mpr hp,TensorProduct.tmul_zero]
  let g := Ideal.Quotient.liftₐ K b fun p hp => RingHom.mem_ker.mp (hk hp)
  have hg (p) : g (Ideal.Quotient.mk K p) = b p := rfl
  have hf (u : M) (p) : f (u ⊗ₜ[F] Ideal.Quotient.mk J p) =
      algebraMap M _ u * Ideal.Quotient.mk K (m p) := by
    unfold f
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    ext i
    change f (g (Ideal.Quotient.mk K (X i))) = Ideal.Quotient.mk K (X i)
    rw [hg,← show m (X i) = X i from map_X _ _,hb,hf,map_one,one_mul]
  ext u
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective u
  change g (f ((1:M) ⊗ₜ[F] Ideal.Quotient.mk J p)) = _
  rw [hf,map_one,one_mul,hg,hb]
  rfl

end Septic.Cost

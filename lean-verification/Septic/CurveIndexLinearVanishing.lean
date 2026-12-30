import Septic.CurveIndexLinearDomain

/-! Записка 04. §7, лемма 4. Простота идеала всех соотношений над произвольным подполем объемлющего поля. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 55000
open MvPolynomial
open scoped Classical TensorProduct
variable {k M D I : Type} [Field k] [Field M] [Field D] [Algebra k M] [Algebra D M]
    {P : Ideal (MvPolynomial I k)}

theorem universal_ideal {T : Type} [CommRing T] [IsDomain T] [Algebra M T]
    [IsAlgClosed M] [Algebra.FiniteType M T]
    (y : I → T) (hk : ∀ f : T →ₐ[M] M, (fun i => f (y i)) ∈ zeroLocus M P)
    (huv : ∀ x ∈ zeroLocus M P, ∃ f : T →ₐ[M] M, ∀ i, f (y i) = x i) :
    (vanishingIdeal M (zeroLocus M P)).IsPrime := by
  have he : vanishingIdeal M (zeroLocus M P) =
      RingHom.ker (aeval y : MvPolynomial I M →ₐ[M] T) := by
    ext p
    rw [mem_vanishingIdeal_iff,RingHom.mem_ker]
    constructor
    · intro h
      by_contra hn
      obtain ⟨f,hf⟩ := finite_evaluation_ne (k:=M) (A:=T) (a:=aeval y p) hn
      exact hf ((comp_aeval_apply y f p).trans (h _ (hk f)))
    intro h x hx
    obtain ⟨f,hf⟩ := huv x hx
    have hu := comp_aeval_apply y f p
    rw [h,map_zero] at hu
    have hv : (fun i => f (y i)) = x := funext hf
    rwa [hv,eq_comm] at hu
  rw [he]
  exact RingHom.ker_isPrime _

theorem tensor_ideal {A : Type} [CommRing A] [IsDomain A] [Algebra k A]
    [IsAlgClosed k] [IsAlgClosed M] [Algebra.FiniteType k A]
    (a : I → A) (ha : ∀ f : A →ₐ[k] M, (fun i => f (a i)) ∈ zeroLocus M P)
    (hx : ∀ x ∈ zeroLocus M P, ∃ f : A →ₐ[k] M, ∀ i, f (a i) = x i) :
    (vanishingIdeal M (zeroLocus M P)).IsPrime := by
  letI := left_tensor_domain k M A
  let u : A →ₐ[k] M ⊗[k] A := Algebra.TensorProduct.includeRight
  refine universal_ideal (T:=M ⊗[k] A) (fun i => u (a i)) ?_ ?_
  · intro f
    exact ha ((f.restrictScalars k).comp u)
  intro x h
  obtain ⟨f,hf⟩ := hx x h
  let r := Algebra.TensorProduct.lift (AlgHom.id M M) f (fun _ _ => Commute.all _ _)
  refine ⟨r,fun i => ?_⟩
  change (1:M) * f (a i) = x i
  rw [one_mul,hf]

theorem geometric_vanishing_top [Finite I]
    [IsAlgClosed k] [IsAlgClosed M] (hp : P.IsPrime) :
    (vanishingIdeal M (zeroLocus M P)).IsPrime := by
  let a := fun i => Ideal.Quotient.mk P (X i)
  refine tensor_ideal (A:=MvPolynomial I k ⧸ P) a ?_ ?_
  · intro f p h
    have he : aeval (fun i => f (a i)) = f.comp (Ideal.Quotient.mkₐ k P) := by
      ext i
      rw [aeval_X]
      rfl
    rw [he,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem.mpr h,map_zero]
  intro x hx
  exact ⟨Ideal.Quotient.liftₐ P (aeval x) (mem_zeroLocus_iff.mp hx),fun i => aeval_X x i⟩

theorem geometric_vanishing (D : Type) [Field D] [Algebra D M] [Finite I]
    [IsAlgClosed k] [IsAlgClosed M] (hp : P.IsPrime) :
    (vanishingIdeal D (zeroLocus M P)).IsPrime := by
  let Q := vanishingIdeal M (zeroLocus M P)
  have he : vanishingIdeal D (zeroLocus M P) = Q.comap (MvPolynomial.map (algebraMap D M)) := by
    ext p
    rw [Ideal.mem_comap,mem_vanishingIdeal_iff,mem_vanishingIdeal_iff]
    change (∀ x ∈ zeroLocus M P, eval₂ (algebraMap D M) x p = 0) ↔
      ∀ x ∈ zeroLocus M P, eval x (MvPolynomial.map (algebraMap D M) p) = 0
    simp only [eval_map]
  rw [he]
  letI : Q.IsPrime := geometric_vanishing_top hp
  infer_instance

end Septic.CurveIndex

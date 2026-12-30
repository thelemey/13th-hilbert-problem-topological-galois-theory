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
    [Algebra k T] [IsScalarTower k M T] [IsAlgClosed M] [Algebra.FiniteType M T]
    (y : I → T) (hk : ∀ q ∈ P, aeval y q = 0)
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
      have hh : (fun i => f (y i)) ∈ zeroLocus M P := by
        intro q hq
        have hu := comp_aeval_apply y (f.restrictScalars k) q
        rw [show aeval y q = 0 from hk q hq,map_zero] at hu
        exact hu.symm
      exact hf ((comp_aeval_apply y f p).trans (h _ hh))
    intro h x hx
    obtain ⟨f,hf⟩ := huv x hx
    have hu := comp_aeval_apply y f p
    rw [h,map_zero] at hu
    have hv : (fun i => f (y i)) = x := funext hf
    rwa [hv,eq_comm] at hu
  rw [he]
  exact RingHom.ker_isPrime _

theorem geometric_vanishing_top [Finite I]
    [IsAlgClosed k] [IsAlgClosed M] (hp : P.IsPrime) :
    (vanishingIdeal M (zeroLocus M P)).IsPrime := by
  letI := left_tensor_domain k M (MvPolynomial I k ⧸ P)
  have he (q : MvPolynomial I k) (h : q ∈ P) := universal_kills (P:=P) (p:=q) M h
  have hh (x : I → M) (h : x ∈ zeroLocus M P) := universal_eval (P:=P) (x:=x) h
  exact universal_ideal (k:=k) (M:=M) (P:=P) (T:=M ⊗[k] (MvPolynomial I k ⧸ P))
    (universalTuple M P) he hh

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

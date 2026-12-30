import Septic.QuarticMotionManyEmbeddings
import Septic.QuarticMotionFractionBranch

/-! Записка 62. §9. Достаточное число ветвей целой алгебры влечёт расщепление в поле. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {R S L M N : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Field L] [Field M] [Field N] [Algebra R S] [Algebra R L] [Algebra L M]
    [Algebra R M] [Algebra S M] [IsScalarTower R L M] [IsScalarTower R S M]
    [IsFractionRing R L] [IsFractionRing S M]
    [FiniteDimensional L M] [Algebra.IsSeparable L M]

theorem fraction_splits {I : Type} [Finite I] (ι : L →+* N) (ψ : I → S →+* N)
    (hi : ∀ x : S, IsIntegral R x)
    (hc : ∀ i r, ψ i (algebraMap R S r) = ι (algebraMap R L r))
    (hin : Injective ψ) (hd : Module.finrank L M ≤ Nat.card I)
    (x : M) : (minpoly L x).Splits ι := by
  choose φ he hφ using fun i => fraction_branch (M:=M) ι (ψ i) hi (hc i)
  letI : Algebra L N := ι.toAlgebra
  let f : I → M →ₐ[L] N := fun i => { φ i with commutes' := hφ i }
  have hf : Injective f := by
    intro i j hij
    apply hin
    apply RingHom.ext
    intro s
    rw [← he i,← he j]
    exact DFunLike.congr_fun hij (algebraMap S M s)
  exact many_embeddings f hf hd x

end Septic.QuarticMotion

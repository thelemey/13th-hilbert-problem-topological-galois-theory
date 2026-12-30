import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

/-! Записка 61. §4. Перенос симметрической функции корней в полином от обратного старшего коэффициента. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}

theorem mv_comp {R S : Type} [CommRing R] [CommRing S] [Algebra M R] [Algebra M S]
    (g : R →ₐ[M] S) (y : Fin n → R) (q : MvPolynomial (Fin n) M) :
    g (MvPolynomial.aeval y q) = MvPolynomial.aeval (g ∘ y) q := by
  have he : g.comp (MvPolynomial.aeval y) = MvPolynomial.aeval (g ∘ y) := by
    ext i
    simp
  exact DFunLike.congr_fun he q

noncomputable def vietaInput (n : ℕ) (f : M[X]) (i : Fin n) : M[X] :=
  C ((-1 : M)^(i.val+1) * f.coeff (n-(i.val+1))) * X

noncomputable def symmetricLift (f : M[X]) {q : MvPolynomial (Fin n) M}
    (hq : q.IsSymmetric) : M[X] :=
  MvPolynomial.aeval (vietaInput n f)
    ((MvPolynomial.esymmAlgEquiv (Fin n) M (Fintype.card_fin n)).symm ⟨q,hq⟩)

theorem specialize_symmetric {q : MvPolynomial (Fin n) M} (hq : q.IsSymmetric)
    (he : ∀ i : Fin n, aeval u (vietaInput n f i) =
      (Finset.univ.val.map x).esymm (i.val+1)) :
    aeval u (symmetricLift f hq) = MvPolynomial.aeval x q := by
  let e := MvPolynomial.esymmAlgEquiv (Fin n) M (Fintype.card_fin n)
  let r := e.symm ⟨q,hq⟩
  have hr : MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) M (i.val+1)) r = q := by
    rw [← MvPolynomial.esymmAlgHom_apply]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨q,hq⟩)
  change aeval u (MvPolynomial.aeval _ r) = _
  rw [mv_comp,← hr,mv_comp]
  congr 2
  funext i
  rw [Function.comp_apply,Function.comp_apply,MvPolynomial.aeval_esymm_eq_multiset_esymm]
  exact he i

end Septic.Motions

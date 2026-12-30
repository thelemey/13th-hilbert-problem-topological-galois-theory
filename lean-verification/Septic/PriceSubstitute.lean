import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.Galois.Basic

/-! Записка 58. §2. Полиномиальные подстановки с действием на коэффициентах. -/
namespace Septic.Price
open MvPolynomial IntermediateField Module
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {n : ℕ} {x : Fin n → M}
variable {G : Type} [Group G] {σ : G →* (M ≃ₐ[k] M)} {τ : G →* (U ≃ₐ[k] U)}
    {L : G → Fin n → MvPolynomial (Fin n) k}

def Coordinates (σ : G →* (M ≃ₐ[k] M)) (x : Fin n → M)
    (L : G → Fin n → MvPolynomial (Fin n) k) : Prop :=
  ∀ g i, aeval x (L g i) = σ g (x i)

def Over (σ : G →* (M ≃ₐ[k] M)) (τ : G →* (U ≃ₐ[k] U)) : Prop :=
  ∀ g (z : U), (τ g z).val = σ g z

theorem coordinates (h : ∀ g i, σ g (x i) ∈ Submodule.span k (Set.range x)) :
    ∃ L, Coordinates σ x L := by
  have hl : Submodule.span k (Set.range x) ≤ (Algebra.adjoin k (Set.range x)).toSubmodule :=
    Submodule.span_le.mpr Algebra.subset_adjoin
  rw [Algebra.adjoin_range_eq_range_aeval] at hl
  have he (g : G) (i : Fin n) : ∃ p : MvPolynomial (Fin n) k, aeval x p = σ g (x i) := hl (h g i)
  choose L hL using he
  exact ⟨L,hL⟩

noncomputable def act (τ : G →* (U ≃ₐ[k] U)) (L : G → Fin n → MvPolynomial (Fin n) k)
    (g : G) : MvPolynomial (Fin n) U →+* MvPolynomial (Fin n) U :=
  eval₂Hom (C.comp (τ g).toAlgHom.toRingHom)
    (fun i => MvPolynomial.map (algebraMap k U) (L g i))

theorem act_const (g : G) (a : U) : act τ L g (C a) = C (τ g a) :=
  eval₂Hom_C _ _ _

theorem act_var (g : G) (i : Fin n) :
    act τ L g (X i) = MvPolynomial.map (algebraMap k U) (L g i) :=
  eval₂Hom_X' _ _ _

theorem act_base (g : G) (p : MvPolynomial (Fin n) k) :
    act τ L g (MvPolynomial.map (algebraMap k U) p) =
      MvPolynomial.map (algebraMap k U) (aeval (L g) p) := by
  let j := MvPolynomial.map (σ:=Fin n) (algebraMap k U)
  have he : (act τ L g).comp j = j.comp (aeval (L g)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change act τ L g (MvPolynomial.map _ (C a)) =
        MvPolynomial.map _ (aeval (L g) (C a))
      rw [map_C,act_const,(τ g).commutes,aeval_C]
      exact (map_C _ _).symm
    intro i
    change act τ L g (MvPolynomial.map _ (X i)) = MvPolynomial.map _ (aeval (L g) (X i))
    rw [map_X,act_var,aeval_X]
  exact DFunLike.congr_fun he p

end Septic.Price

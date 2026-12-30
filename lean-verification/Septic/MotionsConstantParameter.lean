import Septic.MotionsLift
import Septic.FractionDerivation

/-! Записка 61. §5. Продолжение дифференцирования с неподвижным трансцендентным параметром. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}

noncomputable def polyD (D : Derivation k M M) : Derivation k M[X] M[X] where
  toFun := diff D
  map_add' := map_add _
  map_smul' c p := by
    change diff D (c • p) = c • diff D p
    ext i
    rw [coeff_diff,coeff_smul,coeff_smul,coeff_diff]
    exact D.toLinearMap.map_smul _ _
  map_one_eq_zero' := (diff D).map_one_eq_zero
  leibniz' := (diff D).leibniz

variable [Algebra k Ω] [IsScalarTower k M Ω]

theorem constant_parameter (ht : Transcendental M t) (D : Derivation k M M) :
    ∃ d : Derivation k M⟮t⟯ M⟮t⟯, d (AdjoinSimple.gen M t) = 0 ∧
      ∀ a : M, d (algebraMap M M⟮t⟯ a) = algebraMap M M⟮t⟯ (D a) := by
  let K := M⟮t⟯
  let u := AdjoinSimple.gen M t
  let g : M[X] →ₐ[k] K := (aeval u).restrictScalars k
  have he (p : M[X]) : K.val (g p) = aeval t p :=
    (aeval_algHom_apply K.val u p).symm
  have hi : Function.Injective g := fun a b hab => transcendental_iff_injective.mp ht
    ((he a).symm.trans ((congrArg K.val hab).trans (he b)))
  have hs (c : K) : ∃ p q, c = g p / g q := by
    obtain ⟨p,q,hpq⟩ := (mem_adjoin_simple_iff M c.val).mp c.property
    refine ⟨p,q,K.val.injective ?_⟩
    rw [map_div₀]
    change (c : Ω) = K.val (g p) / K.val (g q)
    rw [he,he]
    exact hpq
  obtain ⟨d,hd⟩ := Fraction.extend g (polyD D) hi hs
  have hh (p : M[X]) : d (aeval u p) = aeval u (diff D p) := hd p
  refine ⟨d,?_,?_⟩
  · have h := hh X
    rwa [aeval_X,diff_X,map_zero] at h
  intro a
  simpa only [aeval_C,diff_C] using hh (C a)

end Septic.Motions

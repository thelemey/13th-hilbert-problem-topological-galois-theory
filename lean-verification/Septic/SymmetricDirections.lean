import Septic.PrimitiveField
import Septic.OldDirections

/-! Записка 42, предложение 4. Полевые следствия существования
сжимающего расширения с полной симметрической группой. -/
namespace Septic
open Module IntermediateField MulAction

variable {k E M F P : Type} [Field k] [Field E] [Field M] [Field F] [Field P]
    [Algebra k E] [Algebra k M] [Algebra k F] [Algebra k P]
    [Algebra E M] [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower E M P] [IsScalarTower k E M] [IsScalarTower k E F] [IsScalarTower k F P] [IsScalarTower E F P]
    [CharZero E] [CharZero F] [IsGalois E M] [IsGalois F P]
    [FiniteDimensional E M] [FiniteDimensional E F] [FiniteDimensional F P]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (τ : A7 ≃* (P ≃ₐ[F] P))
    {A : IntermediateField E M} {B : IntermediateField F P}
    (ha : finrank E A = 7) (hb : finrank F B = 7)
    (hn : ¬∀ x : M, algebraMap M (AlgebraicClosure P) x ∈ normalClosure E F (AlgebraicClosure P))

variable {N ι : Type} [Field N] [Algebra E N] [IsGalois E N] [FiniteDimensional E N]
    [Nontrivial ι] (i : ι) (j : F →ₐ[E] N) (π : Equiv.Perm ι ≃* (N ≃ₐ[E] N))
    (hf : j.fieldRange = fixedField ((stabilizer (Equiv.Perm ι) i).map π.toMonoidHom))

include ρ τ ha hb hn hf

theorem symmetric_directions [CharZero M] [CharZero P] (he : Algebra.trdeg k E = 3)
    (ht : Algebra.trdeg k F = 3) (h0 : ¬HasCompression k ρ) (hs : HasCompression k τ) :
    (∀ (δ : Derivation k E E) (η : Derivation k F F) (D : Derivation k P P),
      δ ≠ 0 → ExtendsDerivation δ η → ∀ hv : ExtendsDerivation η D,
        directionIndex hv B = 0) ∧
    HasBadDirection k B ∧
    (∀ η : Derivation k F F, BadAt η B → lineField E η = ⊤) := by
  have hbad := mt (compression_iff_bad_direction ρ A he ha).mpr h0
  refine ⟨fun _ _ _ hd ht hv => old_index_zero ρ τ ha hbad hn hd ht hv hb,
    (compression_iff_bad_direction τ B ht hb).mp hs,fun η hη => ?_⟩
  exact (primitive_symmetric i j π hf (lineField E η)).resolve_left
    (new_line ρ τ ha hbad hn hη)

end Septic

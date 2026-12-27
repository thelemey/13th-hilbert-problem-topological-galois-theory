import Septic.SpreadCover

/-! Записка 39, §§2–3. Аффинные модели базы и накрытия с заданными
полями функций. Оба общих слоя вычисляются тензорными произведениями. -/
namespace Septic
open scoped TensorProduct nonZeroDivisors

theorem localized_fraction {S R F : Type} [CommRing S] [CommRing R] [Field F]
    [Algebra S R] [Algebra R F] [Algebra S F] [IsScalarTower S R F]
    [IsFractionRing R F] (T : Subalgebra S R) (M : Submonoid T) [IsLocalization M R] :
    IsFractionRing T F := by
  letI : FaithfulSMul T F := (faithfulSMul_iff_algebraMap_injective T F).mpr
    ((IsFractionRing.injective R F).comp (show Function.Injective (algebraMap T R) from
      Subtype.val_injective))
  exact fraction_of_localization (R := R) M

theorem generic_equiv {T : Type} [CommRing T] (R U Y : Type)
    [CommRing R] [CommRing U] [CommRing Y] [Algebra T U] [Algebra T R] [Algebra U Y]
    (M : Submonoid T) [IsLocalization M R]
    [IsLocalization (Algebra.algebraMapSubmonoid U M) Y] :
    Nonempty (U ⊗[T] R ≃ₐ[U] Y) :=
  ⟨IsLocalization.algEquiv (Algebra.algebraMapSubmonoid U M) _ _⟩

variable (S C R Y E A : Type) [CommRing S] [Field C] [CommRing R] [CommRing Y] [Field E] [Field A]
    [Algebra S C] [Algebra C R] [Algebra S R] [IsScalarTower S C R]
    [Algebra R Y] [Algebra S Y] [IsScalarTower S R Y]
    [Algebra R E] [Algebra S E] [IsScalarTower S R E]
    [Algebra Y A] [Algebra R A] [IsScalarTower R Y A]
    [Algebra S A] [IsScalarTower S R A]

def SpreadModel (S C R Y E A : Type) [CommRing S] [Field C] [CommRing R] [CommRing Y]
    [Field E] [Field A] [Algebra S C] [Algebra S R] [Algebra R Y] [Algebra S Y]
    [IsScalarTower S R Y] [Algebra R E] [Algebra S E] [IsScalarTower S R E]
    [Algebra Y A] [Algebra R A] [IsScalarTower R Y A]
    [Algebra S A] [IsScalarTower S R A] : Prop :=
  ∃ (T : Subalgebra S R) (U : Subalgebra T Y),
    Algebra.FiniteType S T ∧ Module.Finite T U ∧
    IsFractionRing T E ∧ IsFractionRing U A ∧
    IsLocalization (Algebra.algebraMapSubmonoid T S⁰) R ∧
    IsLocalization (Algebra.algebraMapSubmonoid U (Algebra.algebraMapSubmonoid T S⁰)) Y ∧
    Nonempty (T ⊗[S] C ≃ₐ[T] R) ∧ Nonempty (U ⊗[T] R ≃ₐ[U] Y)

theorem spread_model [IsDomain S] [IsFractionRing S C] [IsFractionRing R E]
    [IsFractionRing Y A] [Algebra.FiniteType C R] [Module.Finite R Y] :
    SpreadModel S C R Y E A := by
  obtain ⟨T,ht,hl⟩ := spread S C R
  let M := Algebra.algebraMapSubmonoid T S⁰
  obtain ⟨U,hu,hl'⟩ := spread_finite_cover (R := R) (Y := Y) M
  refine ⟨T,U,ht,hu,localized_fraction T M,localized_fraction U
    (Algebra.algebraMapSubmonoid U M),hl,hl',?_,?_⟩
  · exact generic_equiv C T R S⁰
  · exact generic_equiv R U Y M

end Septic

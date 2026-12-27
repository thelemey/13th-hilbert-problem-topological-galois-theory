import Septic.DiagonalExistence
import Septic.BadAt

/-! Записка 42, §4. Обратная конструкция скачка при наличии
A₇-расширения поля констант. Порождающий элемент поля степени семь
выбирать не требуется. -/
namespace Septic
open Module IntermediateField MulAction

theorem exists_degree_seven {E M : Type} [Field E] [Field M] [Algebra E M]
    [IsGalois E M] [FiniteDimensional E M] (α : A7 ≃* (M ≃ₐ[E] M)) :
    ∃ B : IntermediateField E M, finrank E B = 7 := by
  letI : IsPretransitive A7 Label := ⟨moveLabel⟩
  refine ⟨fixedField ((stabilizer A7 (0 : Label)).map α.toMonoidHom),?_⟩
  rw [degree_fixed_field]
  refine ((stabilizer A7 (0 : Label)).index_map_equiv α).trans ?_
  rw [index_stabilizer_of_transitive]
  simp [Label]

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [CharZero E] [CharZero M] [IsGalois E M] [FiniteDimensional E M]
    {δ : Derivation k E E} {d : Derivation k M M} {A : IntermediateField E M}

omit [CharZero E] [CharZero M] [IsGalois E M] [FiniteDimensional E M] in
theorem field_tower (T : IntermediateField M (AlgebraicClosure M)) : IsScalarTower k E T := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  exact congrArg (algebraMap M T) (IsScalarTower.algebraMap_apply k E M a)

section General
variable {T : Type} [Field T] [Algebra k T] [Algebra E T] [Algebra M T]
    [IsScalarTower k E T] [IsScalarTower k M T] [IsScalarTower E M T]

def JumpRealized (R : IntermediateField E T) (δ : Derivation k E E)
    (d : Derivation k M M) : Prop :=
  ∃ (_ : IsGalois R T) (_ : FiniteDimensional R T)
    (η : Derivation k R R) (u : Derivation k T T) (hv : ExtendsDerivation η u),
    ExtendsDerivation δ η ∧ ExtendsDerivation d u ∧
    ∃ B : IntermediateField R T, finrank R B = 7 ∧ directionIndex hv B = 6

omit [IsGalois E M] [FiniteDimensional E M] [IsScalarTower k E M] in
theorem jump_of_constant [FiniteDimensional E T] (R : IntermediateField E T)
    [IsGalois R T] (π : A7 ≃* (T ≃ₐ[R] T)) (hm : ExtendsDerivation δ d)
    {z : T} (hz' : z ∉ R) (halg : IsAlgebraic (constants δ) z) : JumpRealized R δ d := by
  letI : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  letI : FiniteDimensional R T := FiniteDimensional.right E R T
  obtain ⟨B,hb⟩ := exists_degree_seven π
  obtain ⟨η,hf,_⟩ := unique_extension (M := R) δ
  letI : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨u,hv,_⟩ := unique_extension (M := T) η
  have hu := compatible_square hm hf hv
  refine ⟨inferInstance,inferInstance,η,u,hv,hf,hu,B,hb,?_⟩
  apply (directionIndex_six_iff π hv B hb).mpr
  refine ⟨z,?_,kills_algebraic u ?_ halg⟩
  · intro he
    obtain ⟨x,rfl⟩ := mem_bot.mp he
    exact hz' x.property
  · intro a
    have hj := hf.trans hv
    exact (hj.mem_field _).mp (hj.field.algebraMap_mem a)

end General
attribute [local instance] field_tower

theorem diagonal_jump (α : A7 ≃* (M ≃ₐ[E] M)) (hm : ExtendsDerivation δ d)
    (ha : finrank E A = 7) (hz : directionIndex hm A = 0)
    {K D : Type} [Field K] [Field D] [Algebra (constants δ) K]
    [Algebra (constants δ) D] [Algebra K D] [IsScalarTower (constants δ) K D]
    [FiniteDimensional (constants δ) K] [FiniteDimensional K D] [IsGalois K D]
    (β : A7 ≃* (D ≃ₐ[K] D)) :
    ∃ (T : IntermediateField M (AlgebraicClosure M)) (R : IntermediateField E T)
      (_ : FiniteDimensional E T),
      finrank E R = 2520 * finrank (constants δ) K ∧
      MeetInBase E M R T ∧ adjoin R (Set.range (algebraMap M T)) = ⊤ ∧
      JumpRealized R δ d := by
  have hn : ¬NewConstant E d := by
    intro hn
    have := (directionIndex_six_iff α hm A ha).mpr hn
    omega
  obtain ⟨T,R,ht,hr,hi,hg,hrg,⟨π⟩,z,hz',halg⟩ :=
    diagonal_existence (hm.regular_of_noNew hn) α β
  exact ⟨T,R,ht,hr,hi,hg,jump_of_constant R π hm hz' halg⟩

end Septic

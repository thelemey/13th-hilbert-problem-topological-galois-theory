import Septic.NinetySectionData

/-! Записка 52. Поле произвольной малой модели после сечения регулярно над полем функции степени 90. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical IntermediateField
variable {F B A P k : Type} [Field F] [Field B] [Field A] [Field P] [Field k]
    [Algebra F B] [Algebra F A] [Algebra B A] [IsScalarTower F B A]
    [Algebra B P] [Algebra F P] [IsScalarTower F B P]
    [Algebra F k] [Algebra k P] [IsScalarTower F k P] {u : Fin 2 → k}

theorem regular_base [CharZero A] [CharZero P] [IsAlgClosed F]
    (hu : IsTranscendenceBasis F u) (hb : AlgebraicIndependent B (algebraMap k P ∘ u))
    (hP : adjoin B (Set.range (algebraMap k P)) = ⊤)
    {r : A} (hr : Transcendental B r) (gen : B⟮r⟯ = ⊤)
    {q : B} (hq : Transcendental F q) :
    ∃ (_ : Algebra A P) (_ : IsScalarTower B A P) (_ : IsScalarTower F A P),
      algebraicClosure A P = ⊥ ∧ Transcendental A (algebraMap k P (u 1)) ∧
      intercept (algebraMap k P (u 1)) r (algebraMap B A q) = algebraMap k P (u 0) := by
  let t := algebraMap k P (u 1)
  let b := algebraMap k P (u 0)
  have he : algebraMap k P ∘ u = ![b,t] := by funext i; fin_cases i <;> rfl
  rw [he] at hb
  obtain ⟨e,he',ht⟩ := parameter_pair hr gen hb q
  letI : Algebra A P := e.toAlgebra
  letI : IsScalarTower B A P := IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  letI : IsScalarTower F A P := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F B P,IsScalarTower.algebraMap_apply F B A,
      IsScalarTower.algebraMap_apply B A P]
  have hi : intercept t r (algebraMap B A q) = b := by
    rw [intercept,← IsScalarTower.algebraMap_apply B A P]
    exact he'
  refine ⟨inferInstance,inferInstance,inferInstance,?_,ht,hi⟩
  apply section_regular (independent_slope hr hq) ht (generate_larger (A:=A) hP)
  rintro _ ⟨a,rfl⟩
  unfold sectionField
  rw [hi]
  exact section_constants hu a

end Septic.Ninety

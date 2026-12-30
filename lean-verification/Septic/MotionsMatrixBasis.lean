import Septic.MotionsFiniteBasis

/-! Записка 61. §6. Число свободных констант выбирается после выбора вложения фактора. -/
namespace Septic.Motions
open IntermediateField Cardinal
open scoped Classical IntermediateField
variable {F k P I : Type} [Field F] [Field k] [Field P]
    [Algebra F k] [Algebra k P] [Algebra F P] [IsScalarTower F k P]
    {u : ℕ → k} {S : Set P}

theorem matrix_basis (I : Type) [Finite I] [IsAlgClosed k]
    (hu : IsTranscendenceBasis F u)
    (hi : AlgebraicIndependent (adjoin F S) (algebraMap k P ∘ u)) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra F K)
      (_ : Algebra K k) (_ : Algebra K P) (_ : IsScalarTower F K k)
      (_ : IsScalarTower F K P) (_ : IsScalarTower K k P) (v : I → k),
      IsTranscendenceBasis K v ∧ AlgebraicIndependent (adjoin K S) (algebraMap k P ∘ v) := by
  obtain ⟨e⟩ := (Cardinal.le_def I ℕ).mp (by rw [mk_nat];exact mk_lt_aleph0.le)
  let R := adjoin F (u '' (Set.range e)ᶜ)
  let K := algebraicClosure R k
  let y := algebraMap k P ∘ u
  let B := adjoin F S
  let D := adjoin B (y '' (Set.range e)ᶜ)
  have he : AlgebraicIndependent D (y ∘ e) := by
    apply IntermediateField.algebraicIndependent_adjoin_iff.mpr
    have hh := (AlgebraicIndependent.iff_adjoin_image_compl (Set.range e)).mp hi
    let j (i : I) : Set.range e := ⟨e i,Set.mem_range_self i⟩
    have hj : Function.Injective j := fun _ _ h => e.injective (congrArg Subtype.val h)
    exact hh.2.comp j hj
  letI : Algebra K P := ((algebraMap k P).comp (algebraMap K k)).toAlgebra
  letI t₁ := IsScalarTower.of_algebraMap_eq (R:=K) (S:=k) (A:=P) fun _ => rfl
  letI t₂ := IsScalarTower.of_algebraMap_eq (R:=F) (S:=K) (A:=k) fun _ => rfl
  letI t₃ := IsScalarTower.of_algebraMap_eq (R:=F) (S:=K) (A:=P) fun a => by
    rw [IsScalarTower.algebraMap_apply F k P];rfl
  refine ⟨K,_,(algebraicClosure.isAlgClosure R k).isAlgClosed,_,_,_,t₂,t₃,t₁,
    _,select_basis hu e,independent_adjoin_algebraic (D:=D) he ?_ ?_⟩
  · intro a
    change IsAlgebraic D (algebraMap k P a.val)
    refine transport_adjoin (algebraMap k P) ?_ ?_ (mem_algebraicClosure_iff.mp a.property)
    · intro c
      rw [← IsScalarTower.algebraMap_apply F k P]
      exact algebraic_mem_of (D.algebraMap_mem (algebraMap F B c))
    rintro _ ⟨j,hj,rfl⟩
    exact algebraic_mem_of (subset_adjoin B _ (Set.mem_image_of_mem y hj))
  exact fun a ha => algebraic_mem_of (D.algebraMap_mem (⟨a,subset_adjoin F S ha⟩ : B))

end Septic.Motions

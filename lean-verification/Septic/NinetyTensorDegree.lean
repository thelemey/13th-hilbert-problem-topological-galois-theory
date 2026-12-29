import Septic.NinetyTensorFull

/-! Записка 52. Равенство степеней при присоединении параметра с обеих сторон. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField
variable {P T K N : Type} [Field P] [Field T] [Field K] [Field N]
    [Algebra P T] [Algebra P K] [Algebra K N] [Algebra P N] [IsScalarTower P K N]
    {j : T →ₐ[P] N} {x : T}

theorem transport_upper {A : Type} [Field A] [Algebra P A] [Algebra A T] [IsScalarTower P A T]
    [Algebra.IsAlgebraic P K] (ht : IsField (K ⊗[P] T)) (gen : adjoin K (Set.range j) = ⊤)
    (B : IntermediateField K N) [Algebra A B] [IsScalarTower P A B]
    [Algebra A N] [IsScalarTower A B N] (g : T →ₐ[A] N) (hg : ∀ x, g x = j x)
    (hz : ∀ S : IntermediateField K N, (∀ a : A, j (algebraMap A T a) ∈ S) → B ≤ S) :
    finrank B N = finrank A T := by
  have he (a : A) : j (algebraMap A T a) = (algebraMap A B a).val := by
    rw [← hg,g.commutes,IsScalarTower.algebraMap_apply A B N]
    rfl
  have hg' : adjoin B (Set.range g) = ⊤ := by
    apply restrictScalars_injective K
    have hu : Set.range g = Set.range j := congrArg Set.range (funext hg)
    rw [restrictScalars_top,restrictScalars_adjoin_eq_sup,hu,gen,sup_top_eq]
  let m := IsScalarTower.toAlgHom P K B
  have hd (a : K) : algebraMap K B a ∈ adjoin A (Set.range m) :=
    subset_adjoin A (Set.range m) (show m a ∈ Set.range m from ⟨a,rfl⟩)
  have hc : adjoin A (Set.range m) = ⊤ := by
    refine generate_constant B _ hd (fun S h => hz S ?_)
    intro a
    rw [he]
    exact h a
  exact tower_degree_exact ht m g hg' hc

theorem transport_rank {A : Type} [Field A] [Algebra P A] [Algebra A T] [IsScalarTower P A T]
    [Algebra.IsAlgebraic P K] (ht : IsField (K ⊗[P] T)) (gen : adjoin K (Set.range j) = ⊤)
    (B : IntermediateField K N) [Algebra A B] [IsScalarTower P A B]
    (he : ∀ a : A, j (algebraMap A T a) = (algebraMap A B a).val)
    (hz : ∀ S : IntermediateField K N, (∀ a : A, j (algebraMap A T a) ∈ S) → B ≤ S) :
    finrank B N = finrank A T := by
  letI : Algebra A N := (B.val.toRingHom.comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : T →ₐ[A] N := { j.toRingHom with commutes' := he }
  exact transport_upper ht gen B g (fun _ => rfl) hz

theorem subfield_unchanged [Algebra.IsAlgebraic P K]
    (ht : IsField (K ⊗[P] T)) (gen : adjoin K (Set.range j) = ⊤)
    (A : IntermediateField P T) (B : IntermediateField K N)
    (hl : ∀ a : A, j a ∈ B)
    (hz : ∀ S : IntermediateField K N, (∀ a : A, j a ∈ S) → B ≤ S) :
    finrank B N = finrank A T := by
  let f : A →+* B := {
    toFun x := ⟨j x,hl x⟩
    map_zero' := Subtype.ext (map_zero j)
    map_one' := Subtype.ext (map_one j)
    map_add' x y := Subtype.ext (map_add j x.val y.val)
    map_mul' x y := Subtype.ext (map_mul j x.val y.val) }
  letI : Algebra A B := f.toAlgebra
  letI : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq fun r =>
    Subtype.ext (j.commutes r).symm
  exact transport_rank (A:=A) ht gen B (fun _ => rfl) hz

theorem parameter_unchanged [Algebra.IsAlgebraic P K]
    (ht : IsField (K ⊗[P] T)) (gen : adjoin K (Set.range j) = ⊤) (x : T) :
    finrank K⟮j x⟯ N = finrank P⟮x⟯ T := by
  have hl : P⟮x⟯ ≤ (K⟮j x⟯.restrictScalars P).comap j :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K (j x))
  refine subfield_unchanged ht gen _ _ (fun a => hl a.property) ?_
  exact fun _ hh => adjoin_simple_le_iff.mpr (hh ⟨x,mem_adjoin_simple_self P x⟩)

end Septic.Ninety

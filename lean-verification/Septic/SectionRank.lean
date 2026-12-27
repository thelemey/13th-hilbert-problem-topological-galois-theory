import Septic.RankAfterConstants
import Septic.FourParameters

/-! Записка 44, §9. Если два наклона и два свободных члена
перешли в базис поля констант, то ранг образа не превосходит двух. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F k Ω : Type} [Field F] [Field k] [Field Ω] [Algebra F Ω] [Algebra k Ω]
    [Algebra F k] [IsScalarTower F k Ω] {y : Label → Ω} {f g h t u : Ω}

theorem four_field (F : Type) [Field F] [Algebra F Ω] (t z u w : Ω) :
    (F⟮t,z⟯⟮u,w⟯).restrictScalars F = adjoin F (Set.range ![w,u,z,t]) := by
  rw [adjoin_adjoin_left]
  congr 1
  ext a
  simp [eq_comm,or_comm,or_left_comm]

theorem algebraic_four {a t z u w : Ω} :
    IsAlgebraic F⟮t,z⟯⟮u,w⟯ a ↔ IsAlgebraic (adjoin F (Set.range ![w,u,z,t])) a :=
  iff_of_eq (congrArg (fun S : IntermediateField F Ω => IsAlgebraic S a)
    (four_field F t z u w))

theorem section_rank (hk : Algebra.trdeg F k = 4) (σ : Ω ≃ₐ[F] Ω)
    (hi : Function.Injective y) (hf : f ∈ crossField F y) (hg : g ∈ crossField F y)
    (hh : h ∈ crossField F y)
    (hc : ∀ a : k, IsAlgebraic F⟮t,f+t*h⟯⟮u,g+u*h⟯ (σ.symm (algebraMap k Ω a))) :
    crossRank k (σ ∘ y) ≤ 2 := by
  let C := crossField F y
  let T := C⟮t,u⟯
  have hm {a : Ω} (ha : a ∈ C) : a ∈ T := T.algebraMap_mem (⟨a,ha⟩ : C)
  have ht : t ∈ T := subset_adjoin C _ (by simp)
  have hu : u ∈ T := subset_adjoin C _ (by simp)
  apply rank_after_constants hk σ (T.restrictScalars F) (six_parameters F hi t u)
  · intro a
    have ha := algebraic_four.mp (hc a)
    apply algebraic_adjoin_of (fun b => algebraic_mem_of (hm (C.algebraMap_mem b))) _ ha
    rintro _ ⟨i,rfl⟩
    apply algebraic_mem_of
    fin_cases i
    · exact add_mem (hm hg) (mul_mem hu (hm hh))
    · exact hu
    · exact add_mem (hm hf) (mul_mem ht (hm hh))
    · exact ht
  · exact fun i => hm (subset_adjoin F _ (Set.mem_range_self i))

end Septic

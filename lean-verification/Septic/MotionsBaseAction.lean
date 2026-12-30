import Septic.MotionsLift
import Septic.MotionsValues
import Septic.PlacesFiniteGeneration

/-! Записка 61. §6. Действие Галуа на полном списке корней и конечная порождённость над константами. -/
namespace Septic.Motions
open IntermediateField Polynomial Module
open scoped Classical IntermediateField
variable {k K L M G : Type} [Field k] [Field K] [Field L] [Field M] [Group G]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    {n m d : ℕ} {x : Fin n → L} {f : K[X]}

theorem Family.base_action [FiniteDimensional K L] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, aeval (x i) f = 0)
    (α : G ≃* (L ≃ₐ[K] L)) :
    ∃ σ : G →* (L ≃ₐ[k] L), (∀ g z, σ g z = α g z) ∧
      ∀ g i, ∃ j, σ g (x i) = x j := by
  let σ : G →* (L ≃ₐ[k] L) := {
    toFun := fun g => (α g).restrictScalars k
    map_one' := by rw [map_one];rfl
    map_mul' := fun g s => by rw [map_mul];rfl }
  refine ⟨σ,fun _ _ => rfl,?_⟩
  let P : L[X] := ∏ l, (X - C (x l))
  have hd : f.map (algebraMap K L) ∣ P := by
    apply (h.lift (A:=L)).vanishing hi
    · intro l;rw [eval_map_algebraMap,hx]
    intro l
    unfold P
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [eval_sub,eval_X,eval_C,sub_self])
  intro g i
  have he : eval (σ g (x i)) P = 0 := by
    obtain ⟨Q,hq⟩ := hd
    rw [hq,eval_mul,eval_map_algebraMap]
    change aeval ((α g).toAlgHom (x i)) f * _ = 0
    rw [aeval_algHom_apply (α g).toAlgHom,hx,map_zero,zero_mul]
  unfold P at he
  rw [eval_prod] at he
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp he
  rw [eval_sub,eval_X,eval_C] at hj
  exact ⟨j,sub_eq_zero.mp hj⟩

theorem galois_fg [FiniteDimensional K L]
    [FiniteDimensional (adjoin k (Set.range (parameters f m))) K] :
    (⊤ : IntermediateField k L).FG := by
  let T := adjoin k (Set.range (parameters f m))
  have ht : T.FG := fg_adjoin_of_finite (Set.finite_range _)
  have he : (⊤ : IntermediateField k K).FG := Places.finite_generation (K:=T) (top_fg ht)
  exact Places.finite_generation he

end Septic.Motions

import Septic.MotionsTheoremOne

/-! Записка 61. §6. Восстановление коэффициентов из размеченных значений над полем определения аргументов. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {L E : Type} [Field L] [Field E] [Algebra L E] {n : ℕ} {P : E[X]}
    {x : Fin n → E} {i j : Fin n}

noncomputable def sample (x : Fin n → E) : degreeLT E n →ₗ[E] (Fin n → E) where
  toFun p i := eval (x i) p.val
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem sample_bijective (hi : Function.Injective x) : Function.Bijective (sample x) := by
  let e := degreeLTEquiv E n
  letI : FiniteDimensional E (degreeLT E n) := FiniteDimensional.of_injective _ e.injective
  have hh : Function.Injective (sample x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    apply Subtype.ext
    by_cases hz : p.val = 0
    · exact hz
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi (fun i => congrFun hp i) ?_
    have he := mem_degreeLT.mp p.property
    rwa [Fintype.card_fin,← Nat.cast_lt (α:=WithBot ℕ),← degree_eq_natDegree hz]
  exact ⟨hh,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).mp hh⟩

theorem coeff_from_values {T : IntermediateField L E} (hi : Function.Injective x)
    (hx : ∀ i, x i ∈ T) (hp : P.natDegree < n)
    (hy : ∀ i, eval (x i) P ∈ T) (j : ℕ) : P.coeff j ∈ T := by
  let u (i : Fin n) : T := ⟨x i,hx i⟩
  let v (i : Fin n) : T := ⟨_,hy i⟩
  have hu : Function.Injective u := fun _ _ he => hi (congrArg T.val he)
  obtain ⟨q,hq⟩ := (sample_bijective hu).surjective v
  have he : q.val.map T.val.toRingHom = P := by
    have hh : q.val.map T.val.toRingHom ∈ degreeLT E n :=
      mem_degreeLT.mpr (degree_map_le.trans_lt (mem_degreeLT.mp q.property))
    have ht : P ∈ degreeLT E n := mem_degreeLT.mpr
      (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hp))
    suffices (⟨_,hh⟩ : degreeLT E n) = ⟨P,ht⟩ from congrArg Subtype.val this
    apply (sample_bijective hi).injective
    funext l
    change eval (T.val.toRingHom (u l)) (q.val.map T.val.toRingHom) = eval (x l) P
    rw [eval_map,eval₂_at_apply]
    exact congrArg T.val (congrFun hq l)
  rw [← he,coeff_map]
  exact (q.val.coeff j).property

end Septic.Motions

import Septic.TorusEquation
import Septic.TorusRoute

/-! Записка 57. §2. Одно присоединение для произвольного блока радикалов. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
variable {E F : IntermediateField k Ω} {d : ℕ} [CharZero Ω]

include hi hy

theorem block (he : ∀ i, x i ∈ E) (hd : n ≤ d) :
    ∃ F, Move E F d ∧ ∀ i, y i ∈ F := by
  let A := generated k x
  let t := wave y 0
  have ha : A ≤ E := adjoin_le_iff.mpr (Set.range_subset_iff.mpr he)
  have ht : Algebra.trdeg k A ≤ d := by
    have hh := trdeg_generators k x
    rw [Cardinal.mk_fin] at hh
    exact hh.trans (by exact_mod_cast hd)
  have hr : IsAlgebraic A t := by
    obtain ⟨p,hp,hm,_⟩ := equation hi hy
    refine ⟨p,hm.ne_zero,?_⟩
    rw [← Polynomial.eval_map_algebraMap,hp,poly_roots]
    exact ⟨0,rfl⟩
  refine ⟨E ⊔ k⟮t⟯,⟨A,ha,ht,t,hr,rfl⟩,fun i => ?_⟩
  have hh : (A⟮t⟯).restrictScalars k ≤ E ⊔ k⟮t⟯ := by
    rw [restrictScalars_adjoin_eq_sup]
    exact sup_le_sup_right ha _
  apply hh
  change y i ∈ (generated k x)⟮wave y 0⟯
  rw [primitive hi hy]
  exact subset_adjoin _ _ (Set.mem_range_self i)

theorem subblock (he : ∀ i, x i ∈ E) (s : Finset (Fin n)) (hd : s.card ≤ d) :
    ∃ F, Move E F d ∧ ∀ i ∈ s, y i ∈ F := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card s = s.card from Fintype.card_coe _)).symm
  let f : Fin s.card → Fin n := Subtype.val ∘ e
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨F,hm,hu⟩ := block (hi.comp f hf) (y:=y ∘ f) (fun i => hy (f i))
    (fun i => he (f i)) hd
  refine ⟨F,hm,fun i h => ?_⟩
  obtain ⟨j,hj⟩ := e.surjective (⟨i,h⟩ : s)
  have he' : f j = i := congrArg Subtype.val hj
  exact he' ▸ (show y (f j) ∈ F from hu j)

end Septic.Torus

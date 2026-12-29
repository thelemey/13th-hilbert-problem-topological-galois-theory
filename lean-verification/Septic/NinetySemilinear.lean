import Septic.NinetyUniform

/-! Записка 52. Полулинейное действие на столбцах и пространство неподвижных векторов. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}
variable (ρ : (M ≃ₐ[k⟮s⟯] M) →* Matrix ι ι k)

noncomputable def act (g : M ≃ₐ[k⟮s⟯] M) (u : ι → M) : ι → M :=
  liftMatrix M (ρ g) *ᵥ (g ∘ u)

theorem act_one (u : ι → M) : act ρ 1 u = u := by
  rw [act,map_one,liftMatrix,map_one,one_mulVec]
  rfl

theorem commute_action (g : M ≃ₐ[k⟮s⟯] M) (C : Matrix ι ι k) (u : ι → M) :
    g ∘ (liftMatrix M C *ᵥ u) = liftMatrix M C *ᵥ (g ∘ u) := by
  funext i
  have hc (i j : ι) : g (liftMatrix M C i j) = liftMatrix M C i j :=
    g.commutes (⟨_,k⟮s⟯.algebraMap_mem (C i j)⟩ : k⟮s⟯)
  simp only [Function.comp_apply,mulVec,dotProduct,map_sum,map_mul,hc]

theorem act_mul (g h : M ≃ₐ[k⟮s⟯] M) (u : ι → M) :
    act ρ (g*h) u = act ρ g (act ρ h u) := by
  rw [act,act,act,commute_action,mulVec_mulVec,map_mul,liftMatrix,liftMatrix,liftMatrix,map_mul]
  rfl

theorem act_add (g : M ≃ₐ[k⟮s⟯] M) (u v : ι → M) :
    act ρ g (u+v) = act ρ g u + act ρ g v := by
  rw [act,show g ∘ (u+v) = (g ∘ u) + (g ∘ v) from
    funext fun _ => map_add g _ _,mulVec_add]
  rfl

theorem act_scale (g : M ≃ₐ[k⟮s⟯] M) (x : M) (u : ι → M) :
    act ρ g (x • u) = g x • act ρ g u := by
  rw [act,show g ∘ (x • u) = g x • (g ∘ u) from
    funext fun _ => map_mul g _ _,mulVec_smul]
  rfl

noncomputable def descended : Submodule k⟮s⟯ (ι → M) where
  carrier := {u | ∀ g, act ρ g u = u}
  zero_mem' := fun g => by
    rw [act,show g ∘ (0 : ι → M) = 0 from funext fun _ => map_zero g,mulVec_zero]
  add_mem' := fun ha hb g => by rw [act_add,ha g,hb g]
  smul_mem' := fun c u hu g => by
    change act ρ g ((algebraMap k⟮s⟯ M c) • u) = (algebraMap k⟮s⟯ M c) • u
    rw [act_scale,g.commutes,hu g]

theorem action_fixed (hu : u ∈ descended ρ) (g : M ≃ₐ[k⟮s⟯] M) :
    g ∘ u = liftMatrix M (ρ g⁻¹) *ᵥ u := by
  conv_lhs => rw [← hu g⁻¹,act,commute_action]
  have he : g ∘ (g⁻¹ : M ≃ₐ[k⟮s⟯] M) ∘ u = u := funext fun i => g.apply_symm_apply _
  rw [he]

theorem uniform_action : Uniform (descended ρ) := by
  intro u hu w g n hn i
  rw [AtLeast,action_value]
  change w.val (((g⁻¹ : M ≃ₐ[k⟮s⟯] M) ∘ u) i) ≤ _
  rw [action_fixed ρ hu]
  exact hn.change _ _

end Septic.Ninety

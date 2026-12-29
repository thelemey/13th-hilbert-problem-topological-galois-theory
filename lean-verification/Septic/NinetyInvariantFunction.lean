import Septic.NinetyExtendedModel
import Septic.NinetyPreimage
import Septic.NinetyTensorIndependent

/-! Записка 52. Функция степени 90 над исходным полем, неподвижная при диагональных автоморфизмах. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField
variable {k M P K T : Type} [Field k] [Field M] [Field P] [Field K] [Field T]
    [Algebra k M] [Algebra k P] [Algebra P K] [Algebra k K] [IsScalarTower k P K]
    [Algebra k T] [Algebra P T] [IsScalarTower k P T]
variable {N : Type} [Field N] [Algebra k N] [Algebra K N] [Algebra P N]
    [IsScalarTower k K N] [IsScalarTower k P N] [IsScalarTower P K N]
    [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed K] [CharZero K] [CharZero N]
    [Algebra.IsAlgebraic P K] {l : k} {s : M} {z : Label → M}
    {G : Type} [Group G] [Fintype G] {τ : G →* (P ≃ₐ[k] P)}
    (ρ : G →* (M ≃ₐ[k⟮s⟯] M))

def FixedDiagonal (τ : G →* (P ≃ₐ[k] P)) (ρ : G →* (M ≃ₐ[k⟮s⟯] M))
    (i : M →ₐ[k] T) (r : T) : Prop :=
  ∀ (g : G) (γ : T ≃ₐ[k] T),
    (∀ a, γ (algebraMap P T a) = algebraMap P T (τ g a)) →
    (∀ b, γ (i b) = i (ρ g b)) → γ r = r

theorem descended_function (m : Model l s z) (hτ : Function.Injective τ)
    (i : M →ₐ[k] T) (j : M →ₐ[k] N) (f : T →ₐ[P] N)
    (h : adjoin P (Set.range i) = ⊤) (gen : adjoin K (Set.range j) = ⊤)
    (he : ∀ x, f (i x) = j x) (hi : Function.Injective (tensorEval K j)) :
    ∃ r : T, FixedDiagonal τ ρ i r ∧ Transcendental P r ∧ finrank P⟮r⟯ T = 90 := by
  have m' := extend_model m hi gen
  obtain ⟨B⟩ := m.layers
  obtain ⟨D⟩ := m'.layers
  obtain ⟨a,ha,b,hb,_,ht,hd⟩ := averaged_pencil m m' B D τ ρ hτ
  obtain ⟨x,hx,rfl⟩ := averaged_preimage he ha
  obtain ⟨y,hy,rfl⟩ := averaged_preimage he hb
  refine ⟨y/x,?_,?_,?_⟩
  · intro g γ hp hm
    rw [map_div₀,averaged_fixed hy g γ hp hm,averaged_fixed hx g γ hp hm]
  · intro hu
    apply ht
    rw [← map_div₀]
    exact (hu.algHom f).tower_top K
  rw [← compositum_degree i j f h gen he hi,map_div₀]
  exact hd

end Septic.Ninety

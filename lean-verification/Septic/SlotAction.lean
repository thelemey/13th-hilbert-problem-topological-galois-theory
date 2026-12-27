import Septic.FormAction
import Septic.Centering

/-! Записка 41, §11. Выбираем перенос тройки. Для повторяющихся
меток оператор нулевой, для остальных он индуцирован перестановкой.
Значение на форме сопряжённых не зависит от выбора. -/
namespace Septic
open Module Function

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [CharZero E] [CharZero M] [Algebra.IsAlgebraic E M] (ht : Algebra.trdeg k E = 3)
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (u : Triple)

def PermutesSeven (ρ : A7 ≃* (M ≃ₐ[E] M)) (y : Label → M) : Prop :=
  ∀ g i, ρ g (y i) = y (g • i)

def Transports (ρ : A7 ≃* (M ≃ₐ[E] M)) (u : Triple)
    (T : (Fin 3 → Label) → Module.End E (Forms k M 3)) : Prop :=
  ∀ v, (¬Injective v → T v = 0) ∧ (Injective v → ∃ g : A7,
    (∀ i, g • u i = v i) ∧ ∀ z : Fin 3 → M, T v (wedge k z) = wedge k (ρ g ∘ z))

include ht in
theorem transports_exist : ∃ T : (Fin 3 → Label) → Module.End E (Forms k M 3),
    Transports ρ u T := by
  obtain ⟨W,hW⟩ := form_action_exists (n := 3) M (by simpa using ht : Algebra.trdeg k E = ↑(3 : ℕ))
  classical
  choose g hg using moveTriple u
  refine ⟨fun v => if h : Injective v then W (ρ (g ⟨v,h⟩)) else 0,fun v => ?_⟩
  dsimp only
  constructor
  · intro hn
    rw [dif_neg hn]
  · intro hi
    rw [dif_pos hi]
    refine ⟨g ⟨v,hi⟩,fun i => DFunLike.congr_fun (hg ⟨v,hi⟩) i,fun z => ?_⟩
    simpa only [one_smul,map_one] using hW (ρ (g ⟨v,hi⟩)) z 1

omit [CharZero E] [CharZero M] [Algebra.IsAlgebraic E M] in
theorem transport_apply {T : (Fin 3 → Label) → Module.End E (Forms k M 3)}
    (hT : Transports ρ u T) {y : Label → M} (hy : PermutesSeven ρ y)
    (v : Fin 3 → Label) : T v (wedge k (y ∘ u)) = wedge k (y ∘ v) := by
  by_cases hv : Injective v
  · obtain ⟨g,hg,he⟩ := (hT v).2 hv
    have hh : ρ g ∘ (y ∘ u) = y ∘ v := funext fun i =>
      (hy g (u i)).trans (congrArg y (hg i))
    rw [he,hh]
  · rw [(hT v).1 hv,LinearMap.zero_apply]
    unfold Injective at hv
    push Not at hv
    obtain ⟨i,j,hij,hn⟩ := hv
    exact ((wedgeAlt k M 3).map_eq_zero_of_eq (y ∘ v) (congrArg y hij) hn).symm

end Septic

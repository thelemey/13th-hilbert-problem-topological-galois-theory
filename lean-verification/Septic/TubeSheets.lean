import Septic.TubeTwists

/-! Записка 36, теорема 5. От (2) и (4) на выбранной компоненте
к вложению (5) и фактору подгруппы централизатора. -/

namespace Septic.Tube

variable {k V I U P H : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup U] [Module k U] [Group P] [Group H]
    {ρ : A7 →* Module.End k V} {L : I → Type}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]

/-- Данные в координатах (4) после выделения переменной V.
U обозначает ненулевую λ-часть, P обозначает Π⁰. -/
def Compatible (f : I → P →* A7) (τ : P →* Module.End k U)
    (j : U →ₗ[k] inter ρ L) : Prop :=
  ∀ x u v i g, (j (τ x u)).val v i g = (j u).val v i (g * f i x)

theorem embedding {f : I → P →* A7} {τ : P →* Module.End k U}
    {j : U →ₗ[k] inter ρ L} (hj : Function.Injective j) (h : Compatible f τ j)
    {S : Subgroup P} {q : S →* A7} (σ : I → MulAut A7)
    (hs : ∀ i (x : S), f i x.val = σ i (q x)) :
    ∃ b : U →ₗ[k] (∀ i, V →ₗ[k] L i), Function.Injective b ∧
      ∀ (x : S) u i v, b (τ x.val u) i v = b u i (ρ (σ i (q x))⁻¹ v) := by
  refine ⟨(regular ρ L).toLinearMap.comp j,(regular ρ L).injective.comp hj,?_⟩
  intro x u i v
  exact twisted ρ L (f := fun i => (f i).comp S.subtype) σ hs x (j u)
    (j (τ x.val u)) (h x.val u) i v

theorem action_kernel [Nontrivial U] (hρ : MovingIrreducible ρ)
    (τ : P →* Module.End k U) {q : P →* A7} (hq : Function.Surjective q)
    (σ : I → MulAut A7) {b : U →ₗ[k] (∀ i, V →ₗ[k] L i)} (hb : Function.Injective b)
    (he : ∀ x u i v, b (τ x u) i v = b u i (ρ (σ i (q x))⁻¹ v)) :
    τ.ker = q.ker := by
  obtain ⟨u,hu⟩ := exists_ne (0 : U)
  have hn : b u ≠ 0 := fun h => hu (hb (h.trans (map_zero b).symm))
  apply le_antisymm
  · refine twists_kernel τ hq hρ σ hn ?_
    intro x hx i v
    have hh := he x u i v
    rw [hx] at hh
    exact hh
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply LinearMap.ext
  intro w
  apply hb
  funext i
  apply LinearMap.ext
  intro v
  rw [he,MonoidHom.mem_ker.mp hx,map_one,inv_one,map_one]
  rfl

/-- Вывод теоремы 5 при заданном вложении и факторизации действия
на листах. Непустота множества орбит не является отдельной гипотезой. -/
theorem sheets [Nontrivial U] [Finite I] (hρ : MovingIrreducible ρ)
    (f : I → P →* A7) (hf : ∀ i, Function.Surjective (f i))
    (τ : P →* Module.End k U) {j : U →ₗ[k] inter ρ L}
    (hj : Function.Injective j) (h : Compatible f τ j)
    (p : P →* H) (T : H) (hc : ∀ x, Commute (p x) T) (hp : p.ker ≤ τ.ker) :
    ∃ (S : Subgroup P) (q : S →* A7) (σ : I → MulAut A7)
      (b : U →ₗ[k] (∀ i, V →ₗ[k] L i)),
      Function.Surjective q ∧ (∀ i (x : S), f i x.val = σ i (q x)) ∧
      Function.Injective b ∧
      (∀ (x : S) u i v, b (τ x.val u) i v = b u i (ρ (σ i (q x))⁻¹ v)) ∧
      (τ.comp S.subtype).ker = q.ker ∧
      (p.comp S.subtype).range ≤ Subgroup.centralizer {T} ∧
      ∃ r : (p.comp S.subtype).range →* A7, Function.Surjective r ∧
        ∀ x, r ((p.comp S.subtype).rangeRestrict x) = q x := by
  obtain ⟨S,q,hq,hs⟩ := common_of_injection f hf
    (fun u => regular ρ L (j u)) ((regular ρ L).injective.comp hj)
  choose σ hσ using hs
  obtain ⟨b,hb,he⟩ := embedding hj h σ hσ
  have hk := action_kernel hρ (τ.comp S.subtype) hq σ hb he
  refine ⟨S,q,σ,b,hq,hσ,hb,he,hk,centralizer_factor _ T (fun x => hc x.val) q hq ?_⟩
  rw [← hk]
  exact fun {_} hx => hp hx

end Septic.Tube

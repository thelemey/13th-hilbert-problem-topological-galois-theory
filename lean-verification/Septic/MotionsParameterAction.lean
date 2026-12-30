import Septic.MotionsGenerated

/-! Записка 61. §6. Действие на чисто трансцендентном расширении, фиксирующее новые переменные. -/
namespace Septic.Motions
open IntermediateField Polynomial Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {n m : ℕ} {x : Fin n → L} {i j : Fin n} {f : L[X]}

variable {ι : Type} {v : ι → E}

omit [Algebra k L] [IsScalarTower k L E] in
theorem parameter_ext (hg : adjoin L (Set.range v) = ⊤)
    {r t : E ≃ₐ[k] E} (hc : ∀ l, r (algebraMap L E l) = t (algebraMap L E l))
    (hv : ∀ i, r (v i) = t (v i)) : r = t := by
  apply AlgEquiv.ext
  intro z
  have hz : z ∈ adjoin L (Set.range v) := by rw [hg];trivial
  refine adjoin_induction L (p:=fun x _ => r x = t x) ?_ hc ?_ ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩;exact hv _
  · intro a b _ _ ha hb;rw [map_add,map_add,ha,hb]
  · intro a _ ha;rw [map_inv₀,map_inv₀,ha]
  · intro a b _ _ ha hb;rw [map_mul,map_mul,ha,hb]

theorem parameter_action (σ : G →* (L ≃ₐ[k] L)) (hg : adjoin L (Set.range v) = ⊤)
    (e : G → E ≃+* E)
    (hc : ∀ g l, e g (algebraMap L E l) = algebraMap L E (σ g l))
    (hv : ∀ g i, e g (v i) = v i) :
    ∃ ρ : G →* (E ≃ₐ[k] E),
      (∀ g l, ρ g (algebraMap L E l) = algebraMap L E (σ g l)) ∧ ∀ g i, ρ g (v i) = v i := by
  have hk (g : G) (c : k) : e g (algebraMap k E c) = algebraMap k E c := by
    rw [IsScalarTower.algebraMap_apply k L E,hc,(σ g).commutes]
  let r (g : G) : E ≃ₐ[k] E := AlgEquiv.ofRingEquiv (hk g)
  have he : r 1 = 1 := by
    refine parameter_ext hg (fun l => ?_) (hv 1)
    exact (hc 1 l).trans (by rw [map_one];rfl)
  have hm (g h : G) : r (g*h) = r g * r h := by
    apply parameter_ext hg
    · intro l
      change e (g*h) _ = e g (e h _)
      rw [hc,hc,hc,map_mul];rfl
    intro i
    change e (g*h) _ = e g (e h _)
    rw [hv,hv,hv]
  exact ⟨⟨⟨r,he⟩,hm⟩,hc,hv⟩

end Septic.Motions

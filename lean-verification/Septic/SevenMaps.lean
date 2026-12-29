import Septic.SevenRelations

/-! Записка 49, §§5–7. Целые соотношения между отображениями
по модулю постоянных. В целевой группе допускается кручение.
Перенос вдоль каждой перестановки выбирается по отдельности. -/
namespace Septic.SevenRelations

variable {X G : Type*} [AddCommGroup G] {P : Label → X → G}

def differences (f : X → G) : X × X → G := fun p => f p.1 - f p.2

def Moving (f : X → G) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∃ p q, n • f p ≠ n • f q

def Transports (P : Label → X → G) : Prop :=
  ∀ g : A7, ∃ (σ : X → X) (τ : G →+ G),
    ∀ i p q, P (g • i) p - P (g • i) q = τ (P i (σ p) - P i (σ q))

theorem respects_maps (h : Transports P) : Respects ℤ (fun i => differences (P i)) := by
  intro c hc g
  obtain ⟨σ,τ,he⟩ := h g
  funext u
  have hh := congrFun hc (σ u.1,σ u.2)
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,differences] at hh ⊢
  simpa only [he,map_sum,map_zsmul,map_zero] using congrArg τ hh

theorem Moving.test {f : X → G} (h : Moving f) (n : ℤ)
    (he : n • differences f = 0) : n = 0 := by
  by_contra hn
  obtain ⟨p,q,hpq⟩ := h n hn
  apply hpq
  apply sub_eq_zero.mp
  rw [← smul_sub]
  exact congrFun he (p,q)

theorem maps_independent (h : Transports P)
    (hd : ∃ a b, Moving (P a - P b)) (hs : Moving (∑ i, P i)) :
    LinearIndependent ℤ (fun i => differences (P i)) := by
  obtain ⟨a,b,hab⟩ := hd
  have hn : a ≠ b := by
    rintro rfl
    obtain ⟨p,q,hne⟩ := hab 1 one_ne_zero
    simp at hne
  refine independent_of_tests (respects_maps h) ⟨a,b,hn,?_⟩ ?_
  · intro n he
    apply hab.test n
    have hh : differences (P a - P b) = differences (P a) - differences (P b) := by
      funext u
      simp only [differences,Pi.sub_apply]
      abel
    rwa [hh]
  · intro n he
    apply hs.test n
    have hh : differences (∑ i, P i) = ∑ i, differences (P i) := by
      funext u
      simp only [differences,Finset.sum_apply,Finset.sum_sub_distrib]
    rwa [hh]

theorem no_constant_relation (h : Transports P)
    (hd : ∃ a b, Moving (P a - P b)) (hs : Moving (∑ i, P i))
    (c : Label → ℤ) (z : G) (hc : ∀ p, ∑ i, c i • P i p = z) : ∀ i, c i = 0 := by
  apply Fintype.linearIndependent_iff.mp (maps_independent h hd hs) c
  funext u
  simp only [Finset.sum_apply,Pi.smul_apply,differences,smul_sub,Finset.sum_sub_distrib,
    hc,sub_self,Pi.zero_apply]

end Septic.SevenRelations

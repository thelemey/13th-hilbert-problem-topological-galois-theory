import Septic.PricePlaneGraph

/-! Записка 58. §§3–4. Из таблицы переходов в моноиде получается представление всей группы. -/
namespace Septic.Price
open Equiv
namespace Plane
variable {n m : ℕ} [NeZero n] {G X B : Type} [Group G] [Monoid B]

namespace Table
variable {T : Table n m} {p : Fin 3 → Fin m → Fin m} {g : Fin 3 → G}

theorem Correct.represent (ht : T.Correct p) (e : Fin n ≃ G)
    (he : e 0 = 1) (hs : ∀ i j, e (T.step i j) = g j * e i)
    (f : Fin n → B) (M : Fin 3 → B) (h₀ : f 0 = 1)
    (hf : ∀ i j, f (T.step i j) = M j * f i) :
    ∃ R : G →* B, (∀ j, R (g j) = M j) ∧
      ∀ P : B → Prop, P 1 → (∀ j a, P a → P (M j * a)) → ∀ u, P (R u) := by
  let F (u : G) := f (e.symm u)
  have he' (i : Fin n) : F (e i) = f i := by simp only [F,e.symm_apply_apply]
  have h₁ : F 1 = 1 := by rw [← he,he',h₀]
  have hm (j : Fin 3) (a : G) : F (g j*a) = M j * F a := by
    obtain ⟨i,rfl⟩ := e.surjective a
    rw [← hs,he',hf,he']
  have mul (a b : G) : F (a*b) = F a * F b := by
    obtain ⟨i,rfl⟩ := e.surjective a
    apply ht.induction (P:=fun t => F (e t * b) = F (e t) * F b) _ _ i
    · rw [he,one_mul,h₁,one_mul]
    intro t j hh
    rw [hs,mul_assoc,hm,hm,hh,mul_assoc]
  refine ⟨{ toFun := F, map_one' := h₁, map_mul' := mul },?_,?_⟩
  · intro j
    have hh := hm j 1
    rw [mul_one,h₁,mul_one] at hh
    exact hh
  intro P hp ha u
  change P (F u)
  obtain ⟨i,rfl⟩ := e.surjective u
  rw [he']
  apply ht.induction (P:=fun t => P (f t)) _ _ i
  · rwa [h₀]
  intro t j hh
  rw [hf]
  exact ha j _ hh

end Table

end Plane

end Septic.Price

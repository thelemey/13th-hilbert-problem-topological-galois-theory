import Septic.CongruenceUnipotent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Записка 27, лемма 3. Из периодичности выводим неподвижность
подпространства, а для вектора — равенство с исходным вектором. -/
namespace Septic.Congruence
variable {A : Type} [Ring A] [Algebra ℚ A] {a : A} {n : ℕ}

def Generator (a : A) : Prop :=
  IsNilpotent (a-1) ∨ ∃ b : A, IsIntegral ℤ b ∧ a = 1+3*b

theorem Generator.power (h : Generator a) (hn : 0 < n) :
    a ∈ Algebra.adjoin ℚ {a^n} := by
  rcases h with hu | ⟨b,hb,rfl⟩
  · exact unipotent_adjoin hu hn
  exact power_adjoin hb hn

omit [Algebra ℚ A] in
theorem Generator.augmented (h : Generator a) : Generator (a,(1 : ℚ)) := by
  rcases h with ⟨j,hj⟩ | ⟨b,hb,rfl⟩
  · left
    refine ⟨j+1,?_⟩
    ext
    · change (a-1)^(j+1) = 0
      rw [pow_succ,hj,zero_mul]
    change ((1:ℚ)-1)^(j+1) = 0
    simp
  right
  refine ⟨(b,0),IsIntegral.pair hb (isIntegral_zero),?_⟩
  ext <;> simp

variable {V : Type} [AddCommGroup V] [Module ℚ V] {f : Module.End ℚ V}

theorem fixed_vector (h : Generator f) (hn : 0 < n) {v : V} (hv : (f^n) v = v) :
    f v = v := by
  have hh (p : Module.End ℚ V × ℚ) (hp : p ∈ Algebra.adjoin ℚ {(f,(1:ℚ))^n}) :
      p.1 v = p.2 • v := by
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      rw [Set.mem_singleton_iff.mp hp]
      change (f^n) v = (1:ℚ)^n • v
      rw [hv,one_pow,one_smul]
    | algebraMap c => rfl
    | add x y _ _ hx hy =>
      change x.1 v + y.1 v = (x.2+y.2) • v
      rw [hx,hy,add_smul]
    | mul x y _ _ hx hy =>
      change x.1 (y.1 v) = (x.2*y.2) • v
      rw [hy,map_smul,hx,mul_comm,mul_smul]
  exact (hh _ (h.augmented.power hn)).trans (one_smul ℚ v)

theorem fixed_space (h : Generator f) (hn : 0 < n) {W : Submodule ℚ V}
    (hw : (f^n) '' (W : Set V) = W) : f '' (W : Set V) = W := by
  have hh (p : Module.End ℚ V) (hp : p ∈ Algebra.adjoin ℚ {f^n}) :
      ∀ v ∈ W, p v ∈ W := by
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      intro v hv
      rw [Set.mem_singleton_iff.mp hp]
      exact (show (f^n) v ∈ (W : Set V) by rw [← hw]; exact ⟨v,hv,rfl⟩)
    | algebraMap c => exact fun v hv => W.smul_mem c hv
    | add x y _ _ hx hy => exact fun v hv => add_mem (hx v hv) (hy v hv)
    | mul x y _ _ hx hy => exact fun v hv => hx _ (hy v hv)
  have hs := hh _ (h.power hn)
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact hs v hv
  intro v hv
  rw [← hw] at hv
  obtain ⟨u,hu,rfl⟩ := hv
  refine ⟨(f^(n-1)) u,?_,?_⟩
  · suffices ∀ j : ℕ, (f^j) u ∈ W from this _
    intro j
    induction j with
    | zero => rw [pow_zero];exact hu
    | succ j ih => rw [pow_succ'];exact hs _ ih
  rw [← Module.End.mul_apply,← pow_succ',Nat.sub_add_cancel hn]

end Septic.Congruence

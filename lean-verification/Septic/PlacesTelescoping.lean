import Septic.WildStabilizer

/-! Записка 59. §3. Ограничение на порядок автоморфизма из группы разложения через телескопическую сумму. -/
namespace Septic.Places
open Wild IsLocalRing
variable {E M : Type} [Field E] [Field M] [Algebra E M] {V : ValuationSubring M}
    {σ : M ≃ₐ[E] M} {x : M}

def decomposition (E : Type) [Field E] [Algebra E M] (V : ValuationSubring M) :
    Subgroup (M ≃ₐ[E] M) where
  carrier := {σ | Preserves V σ}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ z => (hσ (τ z)).trans (hτ z)
  inv_mem' := by
    intro σ h z
    change σ.symm z ∈ V ↔ z ∈ V
    simpa only [σ.apply_symm_apply] using (h (σ.symm z)).symm

theorem fixed_one (hs : σ ∈ decomposition E V) {z : M} (h : Reduces V z 1) :
    Reduces V (σ z) 1 := by
  have he := h.sub (Reduces.one V)
  rw [sub_self] at he
  have hh := Preserves.zero hs he
  rw [map_sub,map_one] at hh
  simpa only [sub_add_cancel,zero_add] using hh.add (Reduces.one V)

theorem differences (hs : σ ∈ decomposition E V) {b : E}
    (h : Reduces V ((σ x - x) / algebraMap E M b) 1) (n : ℕ) :
    Reduces V (((σ^n) x - x) / algebraMap E M b) (n : Resid V) := by
  induction n with
  | zero =>
    rw [pow_zero,AlgEquiv.one_apply,sub_self,zero_div,Nat.cast_zero]
    exact Reduces.zero V
  | succ n ih =>
    have hh := fixed_one (pow_mem hs n) h
    rw [map_div₀,map_sub,(σ^n).commutes] at hh
    have he := hh.add ih
    rw [← add_div,sub_add_sub_cancel] at he
    rw [pow_succ,AlgEquiv.mul_apply,Nat.cast_succ,add_comm]
    exact he

theorem order_vanish (hs : σ ∈ decomposition E V) {b : E}
    (h : Reduces V ((σ x - x) / algebraMap E M b) 1) :
    (orderOf σ : Resid V) = 0 := by
  have he := differences hs h (orderOf σ)
  rw [pow_orderOf_eq_one,AlgEquiv.one_apply,sub_self,zero_div] at he
  exact he.unique (Reduces.zero V)

end Septic.Places

import Septic.TorusFourierInverse

/-! Записка 60. §2. Проектор на собственное пространство одного элемента, совместимый с остальными элементами. -/
namespace Septic.Cost
open Torus Finset Submodule
open scoped Classical
variable {A : Type} [CommGroup A] {k P : Type} [Field k] [Field P] [Algebra k P]
    {τ : A →* (P ≃ₐ[k] P)} {W : Submodule k P} {S : Finset A} {z : P}
    {q : ℕ} [NeZero q] (χ : RootCharacter k q)

def weightSpace (τ : A →* (P ≃ₐ[k] P)) (W : Submodule k P) (S : Finset A) : Set P :=
  {z | z ∈ W ∧ ∀ g ∈ S, ∃ r : ZMod q, τ g z = algebraMap k P (χ.val r) * z}

noncomputable def component (τ : A →* (P ≃ₐ[k] P)) (g : A) (z : P) (r : ZMod q) :=
  ∑ a : ZMod q, algebraMap k P (χ.val (-(r*a))) * τ (g ^ a.val) z

theorem component_sum (τ : A →* (P ≃ₐ[k] P)) (g : A) (z : P) :
    (∑ r, component χ τ g z r) = (q:P) * z := by
  unfold component
  rw [sum_comm]
  have he (a : ZMod q) :
      (∑ r : ZMod q, algebraMap k P (χ.val (-(r*a))) * τ (g ^ a.val) z) =
      (if a = 0 then (q:P) else 0) * τ (g ^ a.val) z := by
    simp only [← sum_mul,← map_sum,← mul_neg,character_sum]
    by_cases h : a = 0 <;> simp [h]
  simp only [he]
  simp

omit [NeZero q] in
theorem periodic_power (g : A) (hg : g ^ q = 1) (n : ℕ) :
    g ^ (n % q) = g ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n q,pow_add,pow_mul,hg,one_pow,mul_one]

theorem component_own (τ : A →* (P ≃ₐ[k] P)) (g : A) (z : P) (r : ZMod q)
    (hg : g ^ q = 1) :
    τ g (component χ τ g z r) = algebraMap k P (χ.val r) * component χ τ g z r := by
  unfold component
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1:ZMod q))
    (fun a => algebraMap k P (χ.val (-(r*a))) * τ (g ^ a.val) z),mul_sum]
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  have he : g ^ (a+1).val = g * g ^ a.val := by
    rw [show a+1 = ((a.val+1:ℕ) : ZMod q) by simp,ZMod.val_natCast,
      periodic_power _ hg,pow_succ']
  rw [Equiv.coe_addRight,he,map_mul τ,AlgEquiv.mul_apply,map_mul,(τ g).commutes,
    ← mul_assoc,← map_mul,← χ.add,show r + -(r * (a + 1)) = -(r*a) by ring]

theorem component_other (g h : A) {c : k} (hz : τ h z = algebraMap k P c * z) (r : ZMod q) :
    τ h (component χ τ g z r) = algebraMap k P c * component χ τ g z r := by
  unfold component
  rw [map_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul,(τ h).commutes,← AlgEquiv.mul_apply,← map_mul,mul_comm h,map_mul,
    AlgEquiv.mul_apply,hz,map_mul,(τ _).commutes,mul_left_comm]

theorem component_mem (hW : ∀ a b, b ∈ W → τ a b ∈ W)
    (hz : z ∈ weightSpace χ τ W S) (g : A) (hg : g^q = 1) (r : ZMod q) :
    component χ τ g z r ∈ weightSpace χ τ W (insert g S) := by
  constructor
  · apply W.sum_mem
    intro i _
    rw [← Algebra.smul_def]
    exact W.smul_mem _ (hW _ _ hz.1)
  intro h hh
  rcases mem_insert.mp hh with rfl|hs
  · exact ⟨r,component_own _ _ _ _ _ hg⟩
  obtain ⟨c,hc⟩ := hz.2 h hs
  exact ⟨c,component_other _ _ _ hc _⟩

end Septic.Cost

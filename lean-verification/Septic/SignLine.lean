import Septic.SignIdentity
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Algebra.Field.Basic

/-! Записка 48, §7. Заключение из коллинеарности и семи равенств (7).
Для противоречия достаточно трёх попарно независимых меток. -/
namespace Septic.SignAverages

variable {F V U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U] (D : V →ₗ[F] V →ₗ[F] U)

def Detects : Prop := ∀ v w, v ≠ 0 → D v w = 0 → ∃ a : F, w = a • v

def Separate (q : Nat → V) : Prop :=
  D (q 0) (q 1) ≠ 0 ∧ D (q 0) (q 2) ≠ 0 ∧ D (q 1) (q 2) ≠ 0

theorem two_outside (alt : ∀ x, D x x = 0) (det : Detects D) (q : Nat → V)
    (sep : Separate D q) {v : V} (hv : v ≠ 0) :
    ∃ i ∈ labels, ∃ j ∈ labels, i ≠ j ∧ D (q i) v ≠ 0 ∧ D (q j) v ≠ 0 := by
  have one : ∀ i j, D (q i) (q j) ≠ 0 → D (q i) v = 0 → D (q j) v ≠ 0 := by
    intro i j hij hi hj
    obtain ⟨a,ha⟩ := det v (q i) hv (by rw [reverse_pair D alt, hi, neg_zero])
    obtain ⟨b,hb⟩ := det v (q j) hv (by rw [reverse_pair D alt, hj, neg_zero])
    apply hij
    rw [ha, hb, map_smul, map_smul, LinearMap.smul_apply, alt, smul_zero, smul_zero]
  obtain ⟨h01,h02,h12⟩ := sep
  by_cases h0 : D (q 0) v = 0
  · exact ⟨1,by decide,2,by decide,by decide,one _ _ h01 h0,one _ _ h02 h0⟩
  by_cases h1 : D (q 1) v = 0
  · exact ⟨0,by decide,2,by decide,by decide,h0,one _ _ h12 h1⟩
  exact ⟨0,by decide,1,by decide,by decide,h0,h1⟩

theorem compare_squares (x p r : V) {t : F} (ht : t ≠ 0)
    (hz : D x (t • r - t⁻¹ • p) = 0) : D x p = t^2 • D x r := by
  rw [map_sub, map_smul, map_smul, sub_eq_zero] at hz
  rw [pow_two, mul_smul, hz, ← mul_smul, mul_inv_cancel₀ ht, one_smul]

theorem line_zero (alt : ∀ x, D x x = 0) (det : Detects D) (q : Nat → V)
    (sep : Separate D q) (h : Nat → F) (hn : ∀ i ∈ labels, h i ≠ 0)
    (hs : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → h i ^ 2 ≠ h j ^ 2)
    (p r : V) (hp : D p r = 0)
    (hz : ∀ i ∈ labels, D (q i) (h i • r - (h i)⁻¹ • p) = 0) :
    p = 0 ∧ r = 0 := by
  have eq := fun i hi => compare_squares D (q i) p r (hn i hi) (hz i hi)
  have hr : r = 0 := by
    by_contra hr
    obtain ⟨a,ha⟩ := det r p hr (by rw [reverse_pair D alt, hp, neg_zero])
    obtain ⟨i,hi,j,hj,hij,hiv,hjv⟩ := two_outside D alt det q sep hr
    have forced : ∀ k ∈ labels, D (q k) r ≠ 0 → h k ^ 2 = a := by
      intro k hk hkr
      have hh := (eq k hk).symm
      rw [ha, map_smul] at hh
      exact sub_eq_zero.mp ((smul_eq_zero_iff_left hkr).mp (by
        rw [sub_smul, hh, sub_self]))
    exact hs i hi j hj hij ((forced i hi hiv).trans (forced j hj hjv).symm)
  refine ⟨?_,hr⟩
  by_contra hpn
  obtain ⟨i,hi,_,_,_,hiv,_⟩ := two_outside D alt det q sep hpn
  apply hiv
  rw [eq i hi, hr, map_zero, smul_zero]

theorem coherent_zero [IsAddTorsionFree U] (alt : ∀ x, D x x = 0) (det : Detects D)
    (q : Nat → V) (sep : Separate D q) (h : Nat → F) (hn : ∀ i ∈ labels, h i ≠ 0)
    (hs : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → h i ^ 2 ≠ h j ^ 2)
    {k : Nat} (hk : k ∈ [1,2,3])
    (hz : ∀ s ∈ layer k, D (labels.map (signed (leftCol h q) s)).sum
      (labels.map (signed (rightCol h q) s)).sum = 0) :
    (labels.map (leftCol h q)).sum = 0 ∧ (labels.map (rightCol h q)).sum = 0 := by
  obtain ⟨hp,he⟩ := averaged D alt h q hk hz
  exact line_zero D alt det q sep h hn hs _ _ hp he

end Septic.SignAverages

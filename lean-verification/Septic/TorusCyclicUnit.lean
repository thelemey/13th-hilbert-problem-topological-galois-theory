import Septic.TorusMonomialPlace
import Septic.TorusCyclicChar

/-! Записка 57. §2. Единица нормирования не может иметь нетривиального собственного характера инерции. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω} {p : ℕ} (ξ : RootCharacter k p)

theorem RootCharacter.zpower (d : ℤ) : ξ.val 1 ^ d = ξ.val d := by
  have hn (l : ℕ) : ξ.val 1 ^ l = ξ.val l := by
    induction l with
    | zero => rw [pow_zero,Nat.cast_zero,ξ.zero]
    | succ i ih => rw [pow_succ,ih,Nat.cast_succ,ξ.add]
  cases d with
  | ofNat l => simpa only [Int.ofNat_eq_natCast,zpow_natCast,Int.cast_natCast] using hn l
  | negSucc l =>
    rw [zpow_negSucc,hn,Int.cast_negSucc]
    apply inv_eq_of_mul_eq_one_right
    rw [← ξ.add,Nat.cast_succ,add_neg_cancel,ξ.zero]

theorem inertia_constant (hc : ConstantUnits k V) (hi : Inertial V σ)
    (hz : V.valuation z = 1) (g : G) {c : k} (h : σ g z = algebraMap k Ω c * z) : c = 1 := by
  obtain ⟨t,ht,_⟩ := reduces_unit hz
  have hr := (hi g z t ht).sub ht
  rw [sub_self,h,← sub_one_mul,← map_one (algebraMap k Ω),← map_sub,reduces_zero_iff,
    map_mul,hz,mul_one] at hr
  by_contra hn
  rw [hc _ (sub_ne_zero.mpr hn)] at hr
  exact lt_irrefl _ hr

def Scales (σ : G →* (Ω ≃ₐ[k] Ω)) (x : Fin n → Ω) : Prop :=
  ∀ i : Fin n, ∃ g, ∀ j, σ g (x j) =
    algebraMap k Ω (ξ.val (if j = i then 1 else 0)) * x j

theorem exponent_dvd (hc : ConstantUnits k V) (hi : Inertial V σ) (hf : Scales ξ σ x)
    (a : Fin n → ℤ) (ha : V.valuation (laurent x a) = 1) (i : Fin n) : (p : ℤ) ∣ a i := by
  obtain ⟨g,hg⟩ := hf i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply ξ.inj
  rw [ξ.zero]
  apply inertia_constant hc hi ha g
  unfold laurent
  rw [map_prod,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => x j ^ a j)
    (mem_univ i),map_zpow₀,hg,if_pos rfl,mul_zpow,← map_zpow₀,ξ.zpower,mul_assoc]
  congr 2
  apply prod_congr rfl
  intro j hj
  rw [map_zpow₀,hg,if_neg (mem_erase.mp hj).1,ξ.zero,map_one,one_mul]

end Septic.Torus

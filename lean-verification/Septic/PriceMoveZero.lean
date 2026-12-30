import Septic.PriceSectionZeros
import Septic.PriceOrbitDegree

/-! Записка 58. §§3, 5. При достаточно больших орбитах сечение можно сдвинуть с заданной точки. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
open IntermediateField
open scoped IntermediateField
variable {b : D} {w : Point k D}
open MulAction Ninety Pic
open scoped Septic.Ninety
variable {G : Type} [Group G] {τ : G →* (D ≃ₐ[k] D)}

def Preserved (τ : G →* (D ≃ₐ[k] D)) (f : Valuation D ℤᵐ⁰ → ℤ) : Prop :=
  ∀ g (w : Point k D), f (translate (τ g) w).val = f w.val

theorem Preserved.stable (hf : Preserved τ f) (g : G) (hz : z ∈ divisorSpace k f) :
    τ g z ∈ divisorSpace k f := by
  intro w
  have he : w.val (τ g z) ≤ WithZero.exp (f (translate (τ g) w).val) := hz (translate (τ g) w)
  rwa [hf g w] at he

theorem Preserved.move [Finite G] [CharZero k] [CharZero D] [IsAlgClosed k]
    (hf : Preserved τ f) (h : CurveField k D) (hd : Degree k f m)
    (hi : Function.Injective τ) (ho : ∀ g : G, orderOf g ≤ n) (hl : n*m < Nat.card G)
    (hb : b ∈ divisorSpace k f) (hn : b ≠ 0) (w : Point k D) :
    ∃ g : G, zeros f (τ g b) w = 0 := by
  let F := fixedField τ.range
  letI : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  letI : FiniteDimensional F D :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield τ.range D) D)
  let π : G ≃* (D ≃ₐ[F] D) :=
    (MonoidHom.ofInjective hi).trans (FixedPoints.toAlgAutMulEquiv τ.range D)
  obtain ⟨t,ht⟩ := generator (D:=F) (w:=w) h
  have hu := ho (π.symm t.val)
  rw [MulEquiv.orderOf_eq,Subgroup.orderOf_coe,ht] at hu
  obtain ⟨T,hs,he⟩ := zeros_degree h hd hn hb
  by_contra! hh
  have hv (g : D ≃ₐ[F] D) : 0 < zeros f b (g • w) := by
    obtain ⟨x,hx⟩ := π.surjective g.symm
    have hw : g • w = translate (τ x) w := by
      apply Subtype.ext
      apply Valuation.ext
      intro z
      exact congrArg w.val (congrArg (fun t : D ≃ₐ[F] D => t z) hx).symm
    rw [hw,zeros,hf x w]
    exact Nat.pos_of_ne_zero (hh x)
  have he' := (full_orbit_le (zeros f b) (fun g => hs _ (hv g)) hv).trans_eq he
  have hr := Nat.mul_le_mul he' hu
  rw [orbit_card,← Nat.card_congr π.toEquiv,mul_comm m] at hr
  exact hl.not_ge hr

theorem Preserved.pair [Finite G] [CharZero k] [CharZero D] [IsAlgClosed k]
    (hf : Preserved τ f) (h : CurveField k D) (hd : Degree k f m)
    (hi : Function.Injective τ) (ho : ∀ g : G, orderOf g ≤ n) (hl : n*m < Nat.card G)
    (hp : 0 < m) (hb : b ∈ divisorSpace k f) (hn : b ≠ 0) :
    ∃ (g : G) (w : Point k D), zeros f (τ g b) w = 0 ∧ 0 < zeros f b w := by
  obtain ⟨T,_,he⟩ := zeros_degree h hd hn hb
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne hp.ne')
  obtain ⟨g,hg⟩ := hf.move h hd hi ho hl hb hn w
  exact ⟨g,w,hg,Nat.pos_of_ne_zero hw⟩

end Septic.Price

import Septic.PriceFourWeights
import Septic.PriceKleinTrace

/-! Записка 58. §7. Две возможности для орбиты, порождённой двумя тройками. -/
namespace Septic.Price
open Equiv Module Module.End
open scoped Classical
variable {k G V : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {f : G →* Module.End k V} {s t : G} {n : ℕ} {u : k} {v : V}

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] in
theorem joint_product {a b : G} {y : k}
    (ha : (f a).HasEigenvector u v) (hb : (f b).HasEigenvector y v) :
    (f (a*b)).HasEigenvector (y*u) v := by
  refine ⟨mem_eigenspace_iff.mpr ?_,ha.2⟩
  rw [map_mul,Module.End.mul_apply,hb.apply_eq_smul,map_smul,ha.apply_eq_smul,mul_smul]

omit [CharZero k] [IsAlgClosed k] in
theorem weight_alternative {a b : G} {y : k} (ht : a*t = t*b) (ht' : b*t = t*a^2)
    (hu : u ≠ 1) (ha : (f a).HasEigenvector u v) (hb : (f b).HasEigenvector y v)
    (h₁ : a^3 = 1) (h₂ : b^3 = 1) (h₃ : (a*b)^3 = 1) (hd : finrank k V ≤ 4) :
    1+f a+(f a)^2 = 0 ∨ 1+f (a*b)+(f (a*b))^2 = 0 := by
  have he := eigen_power ha h₁
  obtain ⟨z,hz,hz'⟩ := orbit_weights ht ht' he ha hb
  have hi := joint_li hz hz' (weight_injective he hu)
  have hn := cubic_square_ne he hu
  by_cases hy : y = 1
  · right
    apply four_annihilator (by rw [← map_pow,h₃,map_one]) hi hd
    intro i
    refine ⟨_,?_,joint_product (hz i) (hz' i)⟩
    fin_cases i <;> simp [hy,hu,hn]
  left
  have hm := cubic_square_ne (eigen_power hb h₂) hy
  apply four_annihilator (by rw [← map_pow,h₁,map_one]) hi hd
  intro i
  refine ⟨_,?_,hz i⟩
  fin_cases i <;> simp [hu,hn,hy,hm]

theorem two_triples {a b : G} (ht : a*t = t*b) (ht' : b*t = t*a^2)
    (hn : a ≠ 1) (hc : a*b = b*a)
    (h₁ : a^3 = 1) (h₂ : b^3 = 1) (h₃ : (a*b)^3 = 1)
    (ha : ∃ x y z, Rotates a x y z) (hb : ∃ x y z, Rotates (a*b) x y z)
    (hi : Function.Injective f) : 5 ≤ finrank k V := by
  by_contra! h
  have hf : f a ≠ 1 := fun hh => hn (hi (hh.trans (map_one f).symm))
  obtain ⟨u,hu,v,hv⟩ := moving_eigen (f a) (by decide : 0 < 3)
    (by rw [← map_pow,h₁,map_one]) hf
  obtain ⟨y,w,hw,hy⟩ := common_weight hc hv
  rcases weight_alternative ht ht' hu hw hy h₁ h₂ h₃ (by omega) with hh|hh
  · obtain ⟨_,_,_,hr⟩ := ha
    exact hr.nonzero hi hh
  obtain ⟨_,_,_,hr⟩ := hb
  exact hr.nonzero hi hh

end Septic.Price

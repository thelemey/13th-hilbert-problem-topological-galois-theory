import Septic.FrobeniusCritical
import Septic.NinetyMonodromy

/-! Записка 54. §3. Ограничение на знак перестановки корней в характеристике 17. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {x a b s : R} {z : Label → R}
open Equiv IntermediateField Module
open scoped IntermediateField
variable {k : Type} [Field k] [CharP k 17] [IsAlgClosed k] [Algebra k R]

theorem sign_test (hi : Function.Injective z) (g : Perm Label)
    (he : delta (z ∘ g) = delta z) : g ∈ A7 := by
  rw [delta_permute] at he
  have hh : (g.sign.val : R) = 1 :=
    mul_right_cancel₀ (delta_ne_zero hi) (he.trans (one_mul _).symm)
  rcases Int.units_eq_one_or g.sign with hg|hg
  · exact Perm.mem_alternatingGroup.mpr hg
  rw [hg] at hh
  have hn : (-1:R) = 1 := by simpa using hh
  exact (two_ne R (by linear_combination -hn)).elim

theorem signed_root (k : Type) [Field k] [CharP k 17] [IsAlgClosed k] [Algebra k R]
    (hp : sevenPolynomial z = poly 14 s) :
    ∃ r : k, delta z = algebraMap k R r * (s^2*(s-13)) := by
  obtain ⟨a,b,ha⟩ := critical_pair (R:=k)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(7:k)^7) (by decide : 0 < 2)
  have he := ha.map (algebraMap k R)
  rw [map_ofNat] at he
  have ht : delta z ^ 2 = (algebraMap k R r * (s^2*(s-13)))^2 := by
    rw [mul_pow,← map_pow,hr,map_neg,map_pow,map_ofNat]
    exact discriminant he hp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hu|hu
  · exact ⟨r,hu⟩
  exact ⟨-r,by rwa [map_neg,neg_mul]⟩

theorem even (hp : sevenPolynomial z = poly 14 s)
    (hi : Function.Injective z) (σ : R ≃ₐ[k] R) (hs : σ s = s)
    (g : Perm Label) (hg : ∀ i, σ (z i) = z (g i)) : g ∈ A7 := by
  obtain ⟨r,hr⟩ := signed_root k hp
  apply sign_test hi
  rw [← map_delta_perm σ g hg,hr]
  simp only [map_sub,map_mul,map_pow,map_ofNat,σ.commutes,hs]

theorem even_group (k : Type) [Field k] [CharP k 17] [IsAlgClosed k] [Algebra k R]
    (hp : sevenPolynomial z = poly 14 s) (hi : Function.Injective z) :
    Ninety.group k s z ≤ A7 := by
  intro g hg
  obtain ⟨σ,hσ⟩ := Ninety.member.mp hg
  exact even hp hi (σ.restrictScalars k) (Ninety.fixes σ) g hσ

end Septic.Frobenius

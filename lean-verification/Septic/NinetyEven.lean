import Septic.NinetyDiscriminant

/-! Записка 52. Над алгебраически замкнутыми константами все автоморфизмы переставляют корни чётно. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}

variable [CharZero k] [IsAlgClosed k] [CharZero M]

theorem signed_value (h : Parameter l) (he : sevenPolynomial z = poly (algebraMap k M l) s) :
    ∃ r : k, delta z = algebraMap k M r * (s^2*(s-branch (algebraMap k M l))) := by
  obtain ⟨a,b,hp⟩ := h.pair
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(7:k)^7) (by decide : 0 < 2)
  have hh := discriminant (h.map (algebraMap k M)) (hp.map (algebraMap k M)) he
  have ht : delta z ^ 2 = (algebraMap k M r * (s^2*(s-branch (algebraMap k M l))))^2 := by
    rw [mul_pow,← map_pow,hr,map_neg,map_pow,map_ofNat]
    exact hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hu|hu
  · exact ⟨r,hu⟩
  exact ⟨-r,by rwa [map_neg,neg_mul]⟩

theorem even_action (h : Parameter l) (he : sevenPolynomial z = poly (algebraMap k M l) s)
    (hi : Function.Injective z) (σ : M ≃ₐ[k] M) (hs : σ s = s)
    (g : Equiv.Perm Label) (hg : ∀ i, σ (z i) = z (g i)) : g ∈ A7 := by
  obtain ⟨r,hr⟩ := signed_value h he
  apply (delta_fixed_iff hi g).mp
  rw [← map_delta_perm σ g hg,hr]
  simp only [branch,map_div₀,map_sub,map_mul,map_pow,map_ofNat,σ.commutes,hs]

end Septic.Ninety

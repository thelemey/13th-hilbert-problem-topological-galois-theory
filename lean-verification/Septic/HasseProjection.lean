import Septic.FrobeniusAssembly
import Septic.FrobeniusKernel

/-! Записка 55. §3. Разложение по двум классам смежности A₇ без деления на порядок группы. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv
open scoped Classical
variable {M : Type} [Field M] {k : Type} [Field k] [Algebra k M] {d : Derivation k M M}
    {ρ : Perm Label →* (M ≃ₐ[k] M)} {W : Label → Label → M}

def transport (ρ : Perm Label →* (M ≃ₐ[k] M)) (W : Label → Label → M) (g : Perm Label)
    (i j : Label) := ρ g (W (g⁻¹ i) (g⁻¹ j))

theorem transport_mul (ρ : Perm Label →* (M ≃ₐ[k] M)) (W : Label → Label → M)
    (g u : Perm Label) : transport ρ W (g*u) = transport ρ (transport ρ W u) g := by
  ext i j
  simp [transport,mul_inv_rev,Perm.mul_apply]

theorem balanced_transport (h : Frobenius.Balanced W) (ρ : Perm Label →* (M ≃ₐ[k] M))
    (g : Perm Label) : Frobenius.Balanced (transport ρ W g) := by
  constructor
  · intro i j
    rw [transport,transport,h.skew,map_neg]
  intro i
  simp only [transport,← map_sum]
  rw [Equiv.sum_comp g⁻¹ (W (g⁻¹ i)),h.rows,map_zero]

theorem balanced_add {Z : Label → Label → M} (h : Frobenius.Balanced W) (hz : Frobenius.Balanced Z) :
    Frobenius.Balanced (W + Z) := by
  constructor
  · intro i j
    simp only [Pi.add_apply,h.skew i j,hz.skew i j,neg_add]
  intro i
  simp only [Pi.add_apply,sum_add_distrib,h.rows,hz.rows,add_zero]

def flip : Perm Label := swap 0 1

theorem flip_sign : flip.sign = -1 := Perm.sign_swap (by decide)

theorem transport_even (h : ∀ g : A7, ∀ i j, ρ g.val (W i j) = W (g • i) (g • j))
    (g : Perm Label) (hg : g.sign = 1) : transport ρ W g = W := by
  have hh : g ∈ alternatingGroup Label := Perm.mem_alternatingGroup.mpr hg
  funext i j
  exact (h ⟨g,hh⟩ (g⁻¹ i) (g⁻¹ j)).trans (by
    change W (g (g⁻¹ i)) (g (g⁻¹ j)) = _
    simp)

theorem transport_odd (h : ∀ g : A7, ∀ i j, ρ g.val (W i j) = W (g • i) (g • j))
    (g : Perm Label) (hg : g.sign = -1) : transport ρ W g = transport ρ W flip := by
  have he : (flip⁻¹*g).sign = 1 := by rw [map_mul,map_inv,flip_sign,hg,inv_mul_cancel]
  have hh := transport_mul ρ W flip (flip⁻¹*g)
  rwa [mul_inv_cancel_left,transport_even h _ he] at hh

theorem symmetric_sum (h : ∀ g : A7, ∀ i j, ρ g.val (W i j) = W (g • i) (g • j))
    (g : Perm Label) :
    transport ρ (W + transport ρ W flip) g = W + transport ρ W flip := by
  have he : transport ρ (W + transport ρ W flip) g =
      transport ρ W g + transport ρ W (g*flip) := by
    rw [transport_mul]
    ext i j
    simp only [transport,Pi.add_apply,map_add]
  rw [he]
  rcases Int.units_eq_one_or g.sign with hg|hg
  · rw [transport_even h g hg,transport_odd h (g*flip) (by rw [map_mul,hg,flip_sign,one_mul])]
  rw [transport_odd h g hg,transport_even h (g*flip) (by rw [map_mul,hg,flip_sign,neg_mul_neg,one_mul]),
    add_comm]

end Septic.HasseWitt

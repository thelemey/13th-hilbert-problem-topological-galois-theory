import Septic.HasseOrthogonal
import Septic.HasseTailValues
import Septic.HasseTriangle

/-! Записка 55. §5. Исчезновение пространства B(X) из записки 54 для поля упорядоченных корней (2). -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv
open scoped Classical
variable {M : Type} [Field M] {k : Type} [Field k] [Algebra k M] {d : Derivation k M M}
    {ρ : Perm Label →* (M ≃ₐ[k] M)} {W : Label → Label → M}
open KaehlerDifferential IntermediateField
open scoped KaehlerDifferential IntermediateField
variable [CharP M 17] [IsAlgClosed k] {t : M} {z : Label → M} (h : CurveField k M)
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M))
variable [CharP k 17] (m : Cover k t z)
    (hp : ∀ g i, σ g (z i) = z (g i)) {four : Bool}

include m hp

theorem Cover.zero_matrix (hd : d t = t) (hb : Frobenius.Balanced W) (hk : InKernel d W)
    (he : ∀ g : A7, ∀ i j, fullAction σ g.val (W i j) = W (g • i) (g • j)) : W = 0 := by
  have ha := m.anti σ hp hd hb hk he
  have hz := m.orthogonal σ hp hd hb hk ha
  have hh := triangle_value hb
  rw [hz,AlternatingMap.zero_apply,eq_comm] at hh
  exact triangle_zero hb he ((mul_eq_zero.mp hh).resolve_left (two_ne M))

theorem Cover.vanishes : Vanishes (evenAction (fullAction σ)) := by
  intro ω hω
  obtain ⟨d,hd⟩ := m.euler_exists
  obtain ⟨hb,hk⟩ := system_coefficients d hω
  have he := system_even m.properties.1 σ m.separating hd hω
  exact coefficients_zero m.properties.1 m.separating hd (m.zero_matrix σ hp hd hb hk he)

theorem Cover.invariants : invariantSpace m.properties.1 (evenAction (fullAction σ)) = ⊥ :=
  (invariant_vanishes _ _).mpr (m.vanishes σ hp)

omit hp in
theorem Cover.exists_zero_invariants :
    ∃ ρ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M), (∀ g i, ρ g (z i) = z (g i)) ∧
      invariantSpace m.properties.1 (evenAction (fullAction ρ)) = ⊥ := by
  obtain ⟨ρ,hρ⟩ := m.galois
  exact ⟨ρ,hρ,m.invariants ρ hρ⟩

end Septic.HasseWitt

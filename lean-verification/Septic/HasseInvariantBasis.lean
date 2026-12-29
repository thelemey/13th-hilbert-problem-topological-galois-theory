import Septic.HasseDiagonalAction
import Septic.HasseWeightTransition

/-! Записка 55. §§3–4. Неподвижные сечения на поле упорядоченных корней. Лемма 3 во всех местах. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges
open Pic Ninety IntermediateField Polynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17] [IsAlgClosed k]
    (m : Cover k t z) {x : Exterior M four}
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))

noncomputable def action (four : Bool) (g : Perm Label) :=
  diagonal (σ g).toRingEquiv.toRingHom g four

def Symmetric (x : Exterior M four) := ∀ g, action σ four g x = x

include m hσ

omit [CharP k 17] [IsAlgClosed k] in
theorem action_coeff (g : Perm Label) (x : Exterior M four) (I : Parts four) :
    coefficient z I (action σ four g x) = σ g (coefficient z I x) :=
  diagonal_coeff (f:=(σ g).toRingEquiv.toRingHom) (g:=g) m.roots.inj (hσ g) x I

theorem symmetric_iff (x : Exterior M four) : Symmetric σ x ↔ Descended k t z x := by
  letI := m.properties.2.1
  letI := finite_parameter m.properties.1.fg m.properties.1.trdeg m.trans
  constructor
  · intro hx I
    obtain ⟨b,hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=k⟮t⟯)
      (coefficient z I x)).mpr (by
        intro g
        obtain ⟨u,rfl⟩ := σ.surjective g
        rw [← action_coeff m σ hσ,hx u])
    rw [← hb]
    exact b.property
  intro hr g
  apply (powerCoordinates m.roots.inj four).injective
  funext I
  change coefficient z I (action σ four g x) = coefficient z I x
  rw [action_coeff m σ hσ]
  exact (σ g).commutes (⟨coefficient z I x,hr I⟩ : k⟮t⟯)

theorem local_basis (w : Place k M) (x : Exterior M four) :
    Symmetric σ x ∧ IntegralAt w.val x ↔
      ∀ I, coefficient z I x ∈ k⟮t⟯ ∧
        w.val ((if 1 < w.val t then t^partWeight I else 1) * coefficient z I x) ≤ 1 := by
  rw [symmetric_iff m σ hσ,forall_and]
  by_cases hv : 1 < w.val t
  · simp only [if_pos hv,weight_transition m hv,Descended]
  simp only [if_neg hv,one_mul]
  exact and_congr_right (fun hr => finite_power_basis m (le_of_not_gt hv) hr)

theorem all_powerWedges (I : Parts four) : Symmetric σ (powerWedge z I) := by
  rw [symmetric_iff m σ hσ]
  intro J
  rw [on_section m.roots.inj]
  split
  · exact one_mem _
  exact zero_mem _


end Wedges

end Septic.HasseWitt

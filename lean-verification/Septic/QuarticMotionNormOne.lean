import Septic.QuarticMotionEndomorphismTrace
import Septic.QuarticMotionAveragedComplement

/-! Записка 62. §6. Достаточность нормы один для неприводимости. -/
namespace Septic.QuarticMotion
open Finset Representation LinearMap Module
open scoped Classical TensorProduct
variable {k G V : Type} [Field k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V}

theorem scalar_fixed [FiniteDimensional k V] [Nontrivial V]
    (h : (∑ g, trace k _ (ρ g) * trace k _ (ρ g⁻¹)) = (Fintype.card G : k))
    {P : Module.End k V} (hp : P ∈ commonFixed (ρ.linHom ρ)) :
    ∃ c : k, c • (1 : Module.End k V) = P := by
  let I : commonFixed (ρ.linHom ρ) := ⟨1,fixed_identity ρ⟩
  have hn : I ≠ 0 := by
    intro he
    exact one_ne_zero (show (1 : Module.End k V) = 0 from congrArg Subtype.val he)
  have ht := (finrank_eq_one_iff_of_nonzero I hn).mp (commutant_rank h)
  have hm : (⟨P,hp⟩ : commonFixed (ρ.linHom ρ)) ∈ Submodule.span k {I} := by
    rw [ht]
    trivial
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨c,congrArg Subtype.val hc⟩

theorem norm_one_irreducible [FiniteDimensional k V]
    (h : (∑ g, trace k _ (ρ g) * trace k _ (ρ g⁻¹)) = (Fintype.card G : k))
    (W : Submodule k V) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hw : W = ⊥
  · exact Or.inl hw
  right
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  letI : Nontrivial V := ⟨x,0,hn⟩
  obtain ⟨P,hp,hπ⟩ := averaged_complement W hW
  obtain ⟨c,rfl⟩ := scalar_fixed h hp
  have hc : c = 1 := by
    apply smul_left_injective k hn
    change c • x = (1 : k) • x
    rw [one_smul]
    exact hπ.map_id x hx
  subst c
  apply top_unique
  intro y _
  simpa only [one_smul,Module.End.one_apply] using hπ.map_mem y

end Septic.QuarticMotion

import Septic.CyclicPoint

/-! Записка 34, лемма 3. Изоморфизм Aut(A₇) ≃ S₇
из действия на семи подгруппах индекса семь. -/
namespace Septic.CyclicTarget
open Equiv MulAction

theorem point_faithful : Function.Injective (stabilizer A7 (α := Label)) := by
  intro i j h
  apply point_unique
  intro g hg
  rw [← mem_stabilizer_iff,← h]
  exact mem_stabilizer_iff.mpr hg

theorem on_points (φ : MulAut A7) :
    ∃ e : Perm Label, ∀ (g : A7) (i : Label), e (g • i) = φ g • e i := by
  have hh (i : Label) : ∃ j : Label,
      (stabilizer A7 i).map φ.toMonoidHom = stabilizer A7 j :=
    (index_seven (((stabilizer A7 i).index_map_equiv φ).trans (point_index i))).exists
  choose f hf using hh
  have hi : Function.Injective f := by
    intro i j h
    apply point_faithful
    ext g
    have he := (hf i).trans ((congrArg (stabilizer A7) h).trans (hf j).symm)
    have hmem : φ g ∈ (stabilizer A7 i).map φ.toMonoidHom ↔
        φ g ∈ (stabilizer A7 j).map φ.toMonoidHom := by rw [he]
    simpa only [Subgroup.mem_map_equiv,MulEquiv.symm_apply_apply] using hmem
  refine ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),fun g i => ?_⟩
  change f (g • i) = φ g • f i
  apply point_faithful
  rw [← hf,stabilizer_smul_eq_stabilizer_map_conj,
    stabilizer_smul_eq_stabilizer_map_conj,← hf]
  ext h
  simp only [Subgroup.mem_map_equiv,MulAut.conj_symm_apply,map_mul,map_inv,
    MulEquiv.symm_apply_apply]

theorem conjugation_bijective :
    Function.Bijective (MulAut.conjNormal (H:=A7)) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro e he
    apply Equiv.ext
    intro i
    change e i = i
    symm
    apply point_unique
    intro g hg
    have he' : e * g.val * e⁻¹ = g.val := congrArg Subtype.val
      (show MulAut.conjNormal e g = g by rw [he];rfl)
    have hc : e * g.val = g.val * e := mul_inv_eq_iff_eq_mul.mp he'
    change g.val (e i) = e i
    change g.val i = i at hg
    exact (DFunLike.congr_fun hc.symm i).trans (congrArg e hg)
  intro φ
  obtain ⟨e,he⟩ := on_points φ
  refine ⟨e,?_⟩
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  rw [MulAut.conjNormal_apply,mul_inv_eq_iff_eq_mul]
  exact Equiv.ext (he g)

noncomputable def automorphisms : MulAut A7 ≃* Perm Label :=
  (MulEquiv.ofBijective _ conjugation_bijective).symm

theorem overgroups {A : Type} [Group A] [Finite A] {G : Subgroup A}
    (e : A7 ≃* G) {t : ℕ} (ht : t ≤ 270) (hh : Nat.card A ≤ 84*(t-1))
    (hc : ∀ z : A, (∀ g : G, z * g.val = g.val * z) → z = 1) :
    Nonempty (A ≃* A7) ∨ Nonempty (A ≃* Perm Label) ∨
      Nonempty (A ≃* alternatingGroup (Fin 8)) :=
  classification e ht hh hc automorphisms

end Septic.CyclicTarget

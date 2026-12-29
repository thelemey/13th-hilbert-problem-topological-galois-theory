import Septic.PencilDescent
import Septic.BranchDerivation

/-! Записка 49, §7. Спуск неоднородного линейного уравнения
усреднением по конечной орбите алгебраического решения.
Полное расширение может быть бесконечным. -/
namespace Septic.Deformation
open Polynomial IntermediateField Finset
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {K : IntermediateField F M} {x a b c : M}

theorem conjugates (K : IntermediateField F M) [Algebra.IsAlgebraic K M] (x : M) :
    (Set.range fun σ : M ≃ₐ[K] M => σ x).Finite := by
  have hh : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  apply Set.Finite.subset (Set.toFinite ((minpoly K x).rootSet M))
  rintro _ ⟨σ,rfl⟩
  rw [mem_rootSet_of_ne (minpoly.ne_zero hh)]
  exact (aeval_algHom_apply σ.toAlgHom x _).trans (by rw [minpoly.aeval,map_zero])

theorem average [CharZero M] [IsGalois K M] (d : Derivation F M M)
    (hd : ∀ (σ : M ≃ₐ[K] M) y, σ (d y) = d (σ y))
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (he : a*d x-b*x = c) :
    ∃ y ∈ K, a*d y-b*y = c := by
  classical
  let S := (conjugates K x).toFinset
  have hs (z) : z ∈ S ↔ ∃ σ : M ≃ₐ[K] M, σ x = z := Set.Finite.mem_toFinset _
  have hn : (S.card : M) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos.mpr ⟨_,(hs x).mpr ⟨AlgEquiv.refl,rfl⟩⟩).ne'
  let t := ∑ z ∈ S, z
  have ht : t ∈ K := by
    apply Diagram.mem_of_invariant
    intro σ
    unfold t
    rw [map_sum]
    apply sum_nbij' σ σ.symm
    · intro z hz
      obtain ⟨τ,rfl⟩ := (hs z).mp hz
      exact (hs _).mpr ⟨τ.trans σ,rfl⟩
    · intro z hz
      obtain ⟨τ,rfl⟩ := (hs z).mp hz
      exact (hs _).mpr ⟨τ.trans σ.symm,rfl⟩
    · exact fun _ _ => σ.symm_apply_apply _
    · exact fun _ _ => σ.apply_symm_apply _
    · exact fun _ _ => rfl
  have hh : a*d t - b*t = S.card * c := by
    unfold t
    rw [map_sum,mul_sum,mul_sum,← sum_sub_distrib]
    apply Eq.trans _ (show ∑ _z ∈ S, c = S.card * c by rw [sum_const,nsmul_eq_mul])
    apply sum_congr rfl
    intro z hz
    obtain ⟨σ,rfl⟩ := (hs z).mp hz
    have hu (w : M) (hw : w ∈ K) : σ w = w := σ.commutes ⟨w,hw⟩
    simpa only [map_sub,map_mul,hu _ ha,hu _ hb,hu _ hc,hd] using congrArg σ he
  refine ⟨t / S.card,K.div_mem ht (K.natCast_mem _),?_⟩
  have hd' : d (S.card : M) = 0 := by
    rw [← map_natCast (algebraMap F M),d.map_algebraMap]
  rw [d.leibniz_div,hd',smul_eq_mul,smul_eq_mul,smul_eq_mul]
  field_simp
  linear_combination (S.card : M)*hh

end Septic.Deformation

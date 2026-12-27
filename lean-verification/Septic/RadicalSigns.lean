import Septic.RadicalSubstitution
import Septic.RootMotion

/-! Записка 43, §§6–7. Смена знака одного радикала продолжается
на алгебраическое замыкание и сохраняет все остальные радикалы. -/
namespace Septic
open IntermediateField Module

variable {ι F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [CharZero F]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] [Fintype ι]
    {a : ι → F} {x : ι → Ω}

theorem radical_sign (h : IndependentSquares a)
    (hx : ∀ i, x i ^ 2 = algebraMap F Ω (a i)) (i : ι) :
    ∃ σ : Ω ≃ₐ[F] Ω, σ (x i) = -x i ∧ ∀ j, j ≠ i → σ (x j) = x j := by
  classical
  let L := adjoin F (Set.range x)
  letI : FiniteDimensional F L := (radical_bound hx).1
  let y (j : ι) : L := ⟨x j,subset_adjoin F _ (Set.mem_range_self j)⟩
  have hy (j) : y j ^ 2 = algebraMap F L (a j) := Subtype.ext (hx j)
  let w (j) := if j = i then -y j else y j
  have hw (j) : w j ^ 2 = algebraMap F L (a j) := by
    unfold w
    split_ifs <;> simp [hy]
  obtain ⟨f,hf⟩ := radical_substitution h hy (radical_degree h hx) hw
  let e := AlgEquiv.ofBijective f f.bijective
  letI : IsAlgClosure L Ω := ⟨inferInstance,⟨fun z =>
    (Algebra.IsAlgebraic.isAlgebraic (R := F) z).tower_top L⟩⟩
  let τ := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv
  have he (z : L) : τ (z : Ω) = (e z : Ω) :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv z
  have hk (z : F) : τ (algebraMap F Ω z) = algebraMap F Ω z :=
    (he (algebraMap F L z)).trans (congrArg L.val (e.commutes z))
  have hs (j : ι) : τ (x j) = (w j : Ω) := (he (y j)).trans (congrArg L.val (hf j))
  refine ⟨AlgEquiv.ofRingEquiv hk,?_,fun j hj => ?_⟩
  · change τ (x i) = -x i
    rw [hs,show w i = -y i by simp [w]]
    rfl
  · change τ (x j) = x j
    rw [hs,show w j = y j by simp [w,hj]]

end Septic

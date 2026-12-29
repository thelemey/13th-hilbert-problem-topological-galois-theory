import Septic.NinetyCompositumAction
import Septic.NinetySectionLift
import Septic.NinetySectionData

/-! Записка 52. Действие на общем сечении продолжает заданное действие на основании и на малом поле. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical IntermediateField
variable {F A P : Type} [Field F] [Field A] [Field P]
    [Algebra F A] [Algebra A P] [Algebra F P] [IsScalarTower F A P] {r q : A} {t : P}
variable {T Ω k B : Type} [Field T] [Field Ω] [Field k] [Field B]
    [Algebra A T] [Algebra F T] [IsScalarTower F A T] [Algebra.IsAlgebraic A T]
    [Algebra F Ω] [Algebra P Ω] [Algebra A Ω] [IsScalarTower A P Ω] [IsScalarTower F P Ω]
    [Algebra F k] [Algebra k P] [Algebra k Ω] [IsScalarTower k P Ω] [IsScalarTower F k P]
    [Algebra B P] [Algebra B T] {u : Fin 2 → k}

theorem section_symmetry [IsAlgClosed F] [CharZero Ω] [IsAlgClosed Ω]
    (hu : IsTranscendenceBasis F u)
    (hi : AlgebraicIndependent F ![r,q]) (ht : Transcendental A (algebraMap k P (u 1)))
    (hb : intercept (algebraMap k P (u 1)) r q = algebraMap k P (u 0))
    (gen : adjoin B (Set.range (algebraMap k P)) = ⊤)
    (j : T →ₐ[A] Ω) (N : IntermediateField P Ω) (hN : adjoin P (Set.range j) = N)
    (τ : P ≃ₐ[k] P) (γ : T ≃ₐ[F] T)
    (hr : γ (algebraMap A T r) = algebraMap A T r)
    (hq : γ (algebraMap A T q) = algebraMap A T q)
    (he : ∀ a : B, j (γ (algebraMap B T a)) = algebraMap P Ω (τ (algebraMap B P a)))
    (hc : ∀ a : B, j (algebraMap B T a) = algebraMap P Ω (algebraMap B P a)) :
    ∃ ν : N ≃ₐ[k] N,
      (∀ a, ν (algebraMap P N a) = algebraMap P N (τ a)) ∧
      ∀ a : T, ∀ b : N, b.val = j a → (ν b).val = j (γ a) := by
  obtain ⟨μ,hμ,hfix⟩ := lift_diagonal j hi ht γ hr hq
  have hp (x : P) : μ (algebraMap P Ω x) = algebraMap P Ω (τ x) := by
    refine generated_fixed (μ.toRingHom.comp (algebraMap P Ω))
      ((algebraMap P Ω).comp τ.toRingEquiv.toRingHom) gen ?_ ?_ x
    · intro a
      change μ (algebraMap P Ω (algebraMap B P a)) = algebraMap P Ω (τ (algebraMap B P a))
      rw [← hc,hμ,he]
    · rintro _ ⟨c,rfl⟩
      change μ (algebraMap P Ω (algebraMap k P c)) = algebraMap P Ω (τ (algebraMap k P c))
      rw [τ.commutes]
      apply hfix
      unfold sectionField
      rw [hb]
      exact section_constants hu c
  obtain ⟨ν,hν⟩ := compositum_action N j.toRingHom hN μ τ γ.toRingEquiv hp hμ
  exact ⟨ν,fun a => Subtype.ext ((hν _).trans (hp a)),fun a b ha =>
    (hν b).trans ((congrArg μ ha).trans (hμ a))⟩

end Septic.Ninety

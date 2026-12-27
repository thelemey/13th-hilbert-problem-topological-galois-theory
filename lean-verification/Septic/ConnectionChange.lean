import Septic.TraceSystem

/-! Записка 42, §2. Смена базиса в дифференциальной системе. -/
namespace Septic
open Module Matrix

variable {k E A : Type} [Field k] [Field E] [Field A]
    [Algebra k E] [Algebra k A] [Algebra E A] {δ : Derivation k E E}
    {d : Derivation k A A} (h : ExtendsDerivation δ d)
    (v v' : Basis (Fin 6) E (TraceFree E A))
    {w w' : Fin 6 → TraceFree E A} (hw : ∀ i, (w i : A) = d (v i : A))
    (hw' : ∀ i, (w' i : A) = d (v' i : A))

theorem transition_apply (u : Fin 6 → E) :
    v.equivFun.symm (connection v v' *ᵥ u) = v'.equivFun.symm u := by
  rw [connection_mul,Basis.equivFun_symm_apply]

include h hw hw' in
theorem transition_system (u : Fin 6 → E) :
    system δ (connection v w) (connection v v' *ᵥ u) =
      connection v v' *ᵥ system δ (connection v' w') u := by
  apply v.equivFun.symm.injective
  rw [transition_apply v v' (system _ _ u)]
  apply Subtype.ext
  rw [← system_formula v h hw,← system_formula v' h hw',transition_apply]

include h hw hw' in
theorem gauge_change :
    (connection v v').map δ + connection v w * connection v v' =
      connection v v' * connection v' w' := by
  ext i j
  change system δ (connection v w) (v.equivFun (v' j)) i =
    (connection v v' *ᵥ v'.equivFun (w' j)) i
  suffices system δ (connection v w) (v.equivFun (v' j)) =
      connection v v' *ᵥ v'.equivFun (w' j) from congrFun this i
  apply v.equivFun.symm.injective
  rw [transition_apply,LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [← system_formula v h hw,LinearEquiv.symm_apply_apply,hw']

end Septic

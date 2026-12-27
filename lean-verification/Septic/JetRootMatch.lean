import Septic.JetMatch

/-! Записка 47. Уравнение с согласованными коэффициентами
влечёт согласованность производных простых корней. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}

structure PolynomialMatch (V : ValuationSubring M) (j : F →+* Resid V)
    (d : Fin 3 → Derivation k M M) (p : Polynomial (Tangent V)) (g : M[X])
    (q : Polynomial (Tangent F)) : Prop where
  generic : p.map (jetMap V.subtype) = g.map (recordJet d)
  special : p.map (jetMap (IsLocalRing.residue V)) = q.map (jetMap j)

namespace PolynomialMatch
variable {p : Polynomial (Tangent V)} {g : M[X]} {q : Polynomial (Tangent F)}

theorem scalars (h : PolynomialMatch V j d p g q) :
    (p.map (scalarPart V)).map V.subtype = g := by
  rw [← scalar_map,h.generic,Polynomial.map_map]
  exact Polynomial.map_id

theorem at_root (h : PolynomialMatch V j d p g q) (hx : g.eval x = 0)
    (hs : q.eval X' = 0) (hn : (q.derivative.eval X').fst ≠ 0)
    (he : Reduces V x (j X'.fst)) : JetMatch V j d x X' := by
  obtain ⟨z,rfl,hz⟩ := he
  have ha : (p.map (scalarPart V)).eval z = 0 := by
    apply (show Function.Injective V.subtype from Subtype.val_injective)
    rw [← mapped_eval,h.scalars,hx,map_zero]
  have hb : (p.map (jetMap (IsLocalRing.residue V))).eval (jetMap j X') = 0 := by
    rw [h.special,mapped_eval,hs,map_zero]
  have hd : ((p.map (jetMap (IsLocalRing.residue V))).derivative.eval (jetMap j X')).fst ≠ 0 := by
    rw [h.special,derivative_map,mapped_eval,jetMap_fst]
    exact (map_ne_zero j).mpr hn
  obtain ⟨w,hw,hp,hj⟩ := match_simple_jet p (y := jetMap j X') hz ha hb hd
  refine ⟨w,?_,hj⟩
  apply jet_unique (p.map (jetMap V.subtype))
  · rw [mapped_eval,hp,map_zero]
  · rw [h.generic,mapped_eval,hx,map_zero]
  · rw [jetMap_fst,hw]; rfl
  · rw [jetMap_fst,hw,scalar_map_slope]
    rw [scalar_derivative,jetMap_fst,← hz,scalar_map_slope] at hd
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hd).map _

theorem lift_root [IsAlgClosed M] (h : PolynomialMatch V j d p g q)
    (hl : IsUnit (p.map (scalarPart V)).leadingCoeff)
    (hs : q.eval X' = 0) (hn : (q.derivative.eval X').fst ≠ 0) :
    ∃ x : M, g.eval x = 0 ∧ JetMatch V j d x X' := by
  have hh : ((p.map (scalarPart V)).map (IsLocalRing.residue V)).eval (j X'.fst) = 0 := by
    rw [← scalar_map,h.special,← jetMap_fst,← scalar_eval,mapped_eval,hs,map_zero,
      TrivSqZeroExt.fst_zero]
  obtain ⟨z,hz,he⟩ := lift_unit_lead hl hh
  have hx : g.eval (V.subtype z) = 0 := by
    rw [← h.scalars,mapped_eval,hz,map_zero]
  exact ⟨_,hx,h.at_root hx hs hn ⟨z,rfl,he⟩⟩

end PolynomialMatch
end Septic.Diagram

import Septic.TopForm
import Mathlib.Tactic.Ring

/-! Записка 40, §2. Внешняя производная двухформы в координатах
трансцендентного базиса. Вторые производные сокращаются попарно. -/
namespace Septic
open Module

variable {k M : Type} [Field k] [Field M] [Algebra k M]

noncomputable def curlTerm (p q r : Derivation k M M) :
    Forms k M 2 →ₗ[k] M :=
  p.toLinearMap.comp ((formEval ![q,r]).restrictScalars k)

noncomputable def exteriorD (x : Fin 3 → M) (d : Fin 3 → Derivation k M M) :
    Forms k M 2 →ₗ[k] Forms k M 3 :=
  (curlTerm (d 0) (d 1) (d 2) - curlTerm (d 1) (d 0) (d 2) +
    curlTerm (d 2) (d 0) (d 1)).smulRight (wedge k x)

theorem curlTerm_apply (p q r : Derivation k M M) (a b c : M) :
    curlTerm p q r (a • wedge k ![b,c]) = p (a * (q b * r c - r b * q c)) := by
  change p (formEval ![q,r] (a • wedge k ![b,c])) = _
  rw [map_smul,smul_eq_mul,formEval_wedge,Matrix.det_fin_two]
  rfl

variable [CharZero M] {x : Fin 3 → M} (hx : IsTranscendenceBasis k x)
    {d : Fin 3 → Derivation k M M} (hd : ∀ i j, d j (x i) = if i = j then 1 else 0)

include hx hd in
theorem exteriorD_apply (a b c : M) :
    exteriorD x d (a • wedge k ![b,c]) = wedge k ![a,b,c] := by
  rw [exteriorD,LinearMap.smulRight_apply,LinearMap.add_apply,LinearMap.sub_apply,
    curlTerm_apply,curlTerm_apply,curlTerm_apply,← top_form_coordinates hx hd (wedge k ![a,b,c]),
    formEval_wedge,Matrix.det_fin_three]
  congr 1
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,Matrix.of_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,show ![a,b,c] 2 = c from rfl]
  simp only [partials_commute hx hd 1 0,partials_commute hx hd 2 0,
    partials_commute hx hd 2 1]
  ring

end Septic

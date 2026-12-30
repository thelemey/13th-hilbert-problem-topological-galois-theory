import Septic.NinetyHodgeSplit

/-! Записка 52. §4. Линейный оператор на всей третьей внешней степени. Нормировка через корень из семи. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

variable [CharZero k]

noncomputable def unscaled (hs : s^2 = -7) : Module.End k (cube k) :=
  let v (f : cube k) := star_exists hs f.property
  let T (f : cube k) : cube k := ⟨(v f).choose,(v f).choose_spec.1⟩
  have ht (f : cube k) : IsStar f.val (T f).val := (v f).choose_spec.2.1
  { toFun := T
    map_add' := fun f g => Subtype.ext <| (ht (f+g)).unique (T (f+g)).property
      (T f+T g).property ((ht f).add (ht g))
    map_smul' := fun u f => Subtype.ext <| (ht (u • f)).unique (T (u • f)).property
      (u • T f).property ((ht f).smul u) }

theorem unscaled_spec (hs : s^2 = -7) (f : cube k) :
    IsStar f.val (unscaled hs f).val ∧ IsStar (unscaled hs f).val ((-7 : k) • f.val) :=
  (star_exists hs f.property).choose_spec.2

theorem unscaled_twice (hs : s^2 = -7) (f : cube k) :
    unscaled hs (unscaled hs f) = (-7 : k) • f :=
  Subtype.ext <| (unscaled_spec hs (unscaled hs f)).1.unique
    (unscaled hs (unscaled hs f)).property ((-7 : k) • f).property (unscaled_spec hs f).2

noncomputable def normalized (hs : s^2 = -7) (r : k) : Module.End k (cube k) :=
  r⁻¹ • unscaled hs

theorem square (hs : s^2 = -7) {r : k} (hr : r^2 = 7) :
    normalized hs r ^ 2 = -1 := by
  apply LinearMap.ext
  intro f
  have hh : (7 : k) ≠ 0 := by norm_num
  rw [sq,Module.End.mul_apply,normalized,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul,unscaled_twice,smul_smul,smul_smul,← sq,inv_pow,hr,
    mul_neg,inv_mul_cancel₀ hh,neg_one_smul,LinearMap.neg_apply,Module.End.one_apply]

theorem eigen_iff (hs : s^2 = -7) (f : cube k) :
    f.val ∈ side s ↔ unscaled hs f = s • f := by
  rw [side_iff hs f.property]
  constructor
  · intro h
    exact Subtype.ext <| (unscaled_spec hs f).1.unique (unscaled hs f).property
      (s • f).property h
  intro h
  have he := (unscaled_spec hs f).1
  rw [h] at he
  exact he

end Hodge

end Septic.Ninety

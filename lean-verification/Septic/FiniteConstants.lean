import Septic.CurveModel
import Septic.ConstantTower

/-! В конечнопорождённом расширении характеристики нуль относительное
алгебраическое замыкание конечно. Для рационального поля используем
целозамкнутость кольца многочленов и подстановку нулей. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin TensorProduct

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem retract_constants {R : Type} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra R E] [IsFractionRing R E] [IsScalarTower k R E] [IsIntegrallyClosed R]
    (φ : R →ₐ[k] k) : algebraicClosure k E = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have ha := mem_algebraicClosure_iff'.mp hz
  have hi : IsIntegral R z := ha.tower_top
  obtain ⟨u,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have hu : IsIntegral k u := (isIntegral_algebraMap_iff (IsFractionRing.injective R E)).mp ha
  have he : u = algebraMap k R (φ u) := by
    by_contra hn
    have hh := ((hu.sub isIntegral_algebraMap).isUnit (sub_ne_zero.mpr hn)).map φ
    rw [map_sub,φ.commutes,Algebra.algebraMap_self,RingHom.id_apply,sub_self] at hh
    exact not_isUnit_zero hh
  exact mem_bot.mpr ⟨φ u,(IsScalarTower.algebraMap_apply k R E (φ u)).trans
    (congrArg (algebraMap R E) he.symm)⟩

theorem pure_constants {ι : Type} {v : ι → E} (h : AlgebraicIndependent k v) :
    algebraicClosure k (adjoin k (Set.range v)) = ⊥ := by
  let R := Algebra.adjoin k (Set.range v)
  letI : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv h.aevalEquiv.toRingEquiv
  exact retract_constants ((MvPolynomial.aeval (0 : ι → k)).comp h.aevalEquiv.symm.toAlgHom)

theorem finite_constants [CharZero k] (h : (⊤ : IntermediateField k E).FG) :
    FiniteDimensional k (algebraicClosure k E) := by
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis k E
  let B := adjoin k (Set.range (Subtype.val : s → E))
  let C := algebraicClosure k E
  letI : Algebra.IsAlgebraic B E := hb.isAlgebraic_field
  letI : FiniteDimensional B E := finite_of_fg_of_isAlgebraic (fg_over B h)
  have hc : algebraicClosure k B = ⊥ := pure_constants hb.1
  exact (regular_degree_dvd hc C.val).1

end Septic

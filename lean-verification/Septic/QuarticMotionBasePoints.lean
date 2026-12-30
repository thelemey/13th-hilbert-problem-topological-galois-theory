import Septic.QuarticMotionSpecialization
import Septic.QuarticMotionEveryPair
import Septic.QuarticMotionNonconstant
import Septic.QuarticMotionJLimit
import Septic.QuarticMotionConstants

/-! Записка 62. §4. В каждой диагональной гиперплоскости есть ненулевой предельный класс J над базой. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable {Y Z p' : Label → M} {r : constants D →+* Resid V}

variable [CharZero M] [IsAlgClosed k]

theorem base_point (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hy : Function.Injective (values x (quartic u v w)))
    (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0) (hij : i ≠ j) :
    ∃ p : Label → M, BasePoint D (values x (J a b z)) p ∧ p i = p j := by
  obtain ⟨V,r,q,hr,hq,he,hH,hp,hc,_⟩ := every_pair hf hx hd hy hs hij
  letI : CharZero (Resid V) := residue_charZero r
  letI : Algebra k (Resid V) := (r.comp (algebraMap k (constants D))).toAlgebra
  obtain ⟨t,ht⟩ := over_closed k hH hp hc.le
  obtain ⟨α,β,γ,_,_,_,hf'⟩ := reduced_equation hq hx
  obtain ⟨l,hl⟩ := J_nonconstant hf' hc hij he
  let p := jPoint t
  have hm (m : Label) : algebraMap k (Resid V) (p m) = eval (q m) (J α β γ) := by
    rw [show p = jPoint t from rfl,jPoint_map,show algebraMap k (Resid V) ∘ t = q from funext ht,
      jPoint_eq hf']
    rfl
  refine ⟨algebraMap k M ∘ p,⟨fun m => IntermediateField.mem_bot.mpr ⟨p m,rfl⟩,
    ⟨l,fun h => hl ?_⟩,V,r,hr,?_⟩,?_⟩
  · rw [← hm,← hm,(algebraMap k M).injective h]
  · intro m
    refine ⟨algebraMap k (constants D) (p m),rfl,?_⟩
    change Reduces V _ (algebraMap k (Resid V) (p m))
    have hh := J_red hq m
    rw [jPoint_eq (septic_product hx),jPoint_eq hf'] at hh
    rw [hm]
    exact hh
  apply congrArg (algebraMap k M)
  apply (algebraMap k (Resid V)).injective
  rw [hm,hm,he]

end Septic.QuarticMotion

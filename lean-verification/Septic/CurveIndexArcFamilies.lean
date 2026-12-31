import Septic.CurveIndexArcFixedData
import Septic.CurveIndexArcSignAction
import Septic.CurveIndexArcCyclicAction
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Записка 04. §2, лемма 3. Существование обеих дуг над произвольным алгебраически замкнутым полем характеристики нуль. -/
namespace Septic.CurveIndex
open PowerSeries Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {q : Fin 4 → F⟦X⟧} {w : Fin 3 → F⟦X⟧} {a : Fin 3 → F}
    {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)} {β : F ≃ₐ[k] F} {t : F}
variable {d : F⟦X⟧} {b : F} {y : Fin 7 → F⟦X⟧} {γ : Equiv.Perm (Fin 7)}
open Equiv
variable {R : Type} [CommRing R] {u v z : F} {ω : k}

theorem tetra_family (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (u v : F) (β : F ≃ₐ[k] F)
      (a : Fin 3 → F) (b : F) (d : F⟦X⟧) (y : Fin 7 → F⟦X⟧),
      AlgebraicIndependent k (twoCoeffs u v) ∧ CompletesArc k (tetraHead u v) a b d y ∧
      (∀ i, actSeries (-1) (1 : F ≃ₐ[k] F) (y i) = y ((liftRot^2).val i)) ∧
      ∀ i, actSeries 1 β (y i) = y (liftFlip.val i) := by
  obtain ⟨F,_,_,u,v,β,hi,hu,hv⟩ := sign_pair k
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨a,b,ha,hf,hb,hn,hh⟩ := fixed_data β
  obtain ⟨d,y,h⟩ := tetra_arc ha hu hv hf hb hn hh
  exact ⟨F,_,_,u,v,β,a,b,d,y,hi,h⟩

theorem triple_family (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (u v : F) (β : F ≃ₐ[k] F)
      (a : Fin 3 → F) (b : F) (d : F⟦X⟧) (y : Fin 7 → F⟦X⟧) (ω : k),
      let e := algebraMap k F ω
      IsPrimitiveRoot e 3 ∧ AlgebraicIndependent k (twoCoeffs u v) ∧
      CompletesArc k (tripleHead e u v) a b d y ∧
      (∀ i, actSeries e (1 : F ≃ₐ[k] F) (y i) = y (liftFirst.val i)) ∧
      ∀ i, actSeries 1 β (y i) = y (liftLast.val i) := by
  obtain ⟨F,_,_,u,v,β,a,b,hi,hu,hv,ha,hf,hb,hn,hh⟩ := cyclic_pair k
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨ω,hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 3
  have he := hω.map_of_injective (algebraMap k F).injective
  obtain ⟨d,y,h⟩ := triple_arc ha he.pow_eq_one (β.commutes ω) hu hv hf hb hn hh
  exact ⟨F,_,_,u,v,β,a,b,d,y,ω,he,hi,h⟩

end Septic.CurveIndex

import Septic.NinetyRecoverLabels
import Septic.NinetyRecoverModel
import Septic.NinetyChosen

/-! Записка 52. §8. Прописанная инвариантная функция восстанавливается по сечению для любого заданного λ. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P Ω : Type} [Field k] [Field P] [Field Ω] [Algebra k P] [Algebra k Ω]
    [Algebra P Ω] [IsScalarTower k P Ω] {K : IntermediateField k Ω}
variable {l : k} {τ : A7 →* (P ≃ₐ[k] P)}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 110000 in
theorem recovering_section [IsAlgClosed k] [CharZero k] [CharZero P] [Algebra ℚ k]
    [Algebra.IsAlgebraic K Ω] {a : P} (ha : Transcendental k a) (ha' : ∀ g, τ g a = a)
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hl : Parameter l) (hf : (⊤ : IntermediateField k P).FG) (hi : Function.Injective τ) :
    ∃ (N : IntermediateField P (AlgebraicClosure P)) (s : N) (z : Label → N),
      LabelSection τ l s z ∧ Recovers K a z := by
  obtain ⟨F,_,_,_,_,_,_,_,u,B,σ,q,C,hu,hb,hP,hσ,he,hq,hq',hqv,hiC,hC⟩ :=
    conjugate_model (K:=K) ha ha' hk hf hi
  letI : CharZero F := ⟨by
    intro m n h
    have hh := congrArg (algebraMap F k) h
    simpa only [map_natCast,Nat.cast_inj] using hh⟩
  obtain ⟨c,hc,rfl⟩ := hl.descend F
  obtain ⟨M,s,z,_,m⟩ := exists_model hc
  letI : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  obtain ⟨_,_,_,ρ,hρ⟩ := m.properties
  obtain ⟨T,_,_,_,_,r,y,w,hw,hin,hy,hr,hd,ha⟩ :=
    product_labels m hσ ρ.toMonoidHom (fun g i => g • i) hρ
  letI : CharZero T := charZero_of_injective_algebraMap (algebraMap F T).injective
  have hc (g : A7) (a : B) : τ g (algebraMap B P a) = algebraMap B P (σ g a) := (he g a).symm
  rw [← hqv]
  obtain ⟨N,t,v,h⟩ := recovering_labels hu hb hiC hC hP hc hq hq' m.parameter hw hin hy hr hd ha
  exact ⟨N,t,v,h⟩

end Septic.Ninety

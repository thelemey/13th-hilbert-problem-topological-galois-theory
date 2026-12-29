import Septic.HassePairRestriction

/-! Записка 55. §§6–7. Данные хорошей специализации на поле разложения. Совместимость с группой изначально не требуется. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {K M : Type} [Field K] [Field M] [Algebra K M]

def Specializes (M : Type) [Field M] [Algebra K M] (a b c l : K) : Prop :=
  ∃ (V : ValuationSubring M) (k : Type) (_ : Field k) (_ : IsAlgClosed k)
    (_ : Algebra k (Resid V)) (_ : CharP (Resid V) 17) (t : Resid V),
    Transcendental k t ∧ Reduces V (algebraMap K M l) 14 ∧
    Reduces V (algebraMap K M a) t ∧ Reduces V (algebraMap K M b) t ∧
    Reduces V (algebraMap K M c) (t^6) ∧ BaseResidue K k⟮t⟯ V ∧ BaseLifts K k⟮t⟯ V

theorem residue_characteristic {V : ValuationSubring M} (k : Type) [Field k]
    [Algebra k (Resid V)] [CharP (Resid V) 17] : CharP k 17 where
  cast_eq_zero_iff n := by
    let j := algebraMap k (Resid V)
    rw [← CharP.cast_eq_zero_iff (Resid V) 17 n,← map_natCast j,map_eq_zero_iff j j.injective]

variable {Ω : Type} [Field Ω] [Algebra K Ω] [CharZero K] {F : IntermediateField K Ω}
    [IsAlgClosed F] {a b c : Ω} {r : K} {x : Label → Ω}

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem split_specializes (hr : r^2 = 21) (hi : AlgebraicIndependent K ![a,b,c])
    (hf : F ≤ pairClosure K (b-a) (c-a^6)) (B C : F⟮a⟯)
    (hB : B.val = b) (hC : C.val = c) (x : Label → Ω) :
    Specializes (labelField F⟮a⟯ x) (parameter F a) B C (algebraMap K F⟮a⟯ ((3+2*r)/9)) := by
  let L := labelField F⟮a⟯ x
  letI : Algebra F L := ((algebraMap F⟮a⟯ L).comp (algebraMap F F⟮a⟯)).toAlgebra
  letI : IsScalarTower F F⟮a⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra K L := ((algebraMap F⟮a⟯ L).comp (algebraMap K F⟮a⟯)).toAlgebra
  let j : L →ₐ[K] Ω := { L.val.toRingHom with commutes' := fun _ => rfl }
  let p := algebraMap F⟮a⟯ L (parameter F a)
  let q := algebraMap F⟮a⟯ L B
  let s := algebraMap F⟮a⟯ L C
  have hp : j p = a := rfl
  have hq : j q = b := hB
  have hs : j s = c := hC
  have ht : AlgebraicIndependent K ![p,q,s] := by
    apply AlgebraicIndependent.of_comp j
    rw [show j ∘ ![p,q,s] = ![a,b,c] by
      funext i;fin_cases i
      · exact hp
      · exact hq
      · exact hs]
    exact hi
  have hu (z : F) : IsAlgebraic K⟮q-p,s-p^6⟯ (algebraMap F L z) := by
    apply reflect_pair j
    rw [map_sub,map_sub,map_pow,hp,hq,hs]
    exact pair_algebraic.mp (hf z.property)
  obtain ⟨V,t,hv,hl,ha,hb,hc,hk,htr,hbase,hlift⟩ := pair_specialization (M:=L) (F:=F) hr ht hu
  obtain ⟨h₁,h₂⟩ := on_simple_base (a:=a) (F:=F) (M:=L) hbase hlift
  exact ⟨V,residueOf F V,inferInstance,hk,inferInstance,hv,t,htr,hl,ha,hb,hc,h₁,h₂⟩

end Septic.HasseWitt

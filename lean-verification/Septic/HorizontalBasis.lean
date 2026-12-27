import Septic.SystemIndex
import Septic.TraceRestriction

/-! Записка 42, §2. Ненулевое решение даёт целый базис горизонтальных
векторов над E. Здесь достаточно простоты степени семь. -/
namespace Septic
open Module IntermediateField

set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra k M] [Algebra E M]
    [CharZero E] [IsGalois E M] [FiniteDimensional E M]
    {δ : Derivation k E E} {d : Derivation k M M} (hd : ExtendsDerivation δ d)
    (A : IntermediateField E M)

local instance (priority := high) : SMul (constants δ) (intersection hd.field A) :=
  Algebra.toSMul

local instance (priority := high) : Module (constants δ) (intersection hd.field A) :=
  Algebra.toModule

theorem nonzero_horizontal (hs : 0 < directionIndex hd A) :
    ∃ x : A, x ∉ (⊥ : IntermediateField E A) ∧ d (x : M) = 0 := by
  letI : Nontrivial (LinearMap.ker (constantTrace hd A)) :=
    Module.nontrivial_of_finrank_pos hs
  obtain ⟨z,hz⟩ := exists_ne (0 : LinearMap.ker (constantTrace hd A))
  let x := traceEmbedding hd A z
  refine ⟨x.val,?_,(traceEmbedding_range hd A x).mp ⟨z,rfl⟩⟩
  intro he
  obtain ⟨a,ha⟩ := mem_bot.mp he
  have ht := LinearMap.mem_ker.mp x.property
  rw [← ha,Algebra.trace_algebraMap,nsmul_eq_mul] at ht
  have h0 := (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr finrank_pos.ne')
  apply hz
  apply traceEmbedding_injective hd A
  rw [map_zero]
  exact Subtype.ext (ha.symm.trans (h0 ▸ map_zero (algebraMap E A)))

variable [Algebra k A] {η : Derivation k A A}
    (hη : ExtendsDerivation δ η) (hm : ExtendsDerivation η d)

include hη hm in
theorem horizontal_basis (ha : finrank E A = 7) (hs : 0 < directionIndex hd A) :
    ∃ b : Basis (Fin 6) E (TraceFree E A), ∀ i, η (b i : A) = 0 := by
  obtain ⟨x,hx,h0⟩ := nonzero_horizontal hd A hs
  have he : η x = 0 := (algebraMap A M).injective ((hm x).symm.trans
    (h0.trans (map_zero _).symm))
  obtain ⟨b,hb⟩ := centered_basis E ha hx
  refine ⟨b,fun i => ?_⟩
  have hp : η (x^(i.val+1)) = 0 := by
    rw [η.leibniz_pow,he,smul_zero,smul_zero]
  have ht : Algebra.trace E A (x^(i.val+1)) ∈ constants δ := by
    change δ _ = 0
    rw [trace_subfield hd A hm,hp,map_zero]
  have hc : δ (Algebra.trace E A (x^(i.val+1)) / 7) = 0 :=
    (constants δ).div_mem ht (by norm_cast; exact (constants δ).natCast_mem 7)
  rw [hb,map_sub,hη _,hp,hc,map_zero,sub_zero]

include hη hm in
theorem independent_solutions (ha : finrank E A = 7) (hs : directionIndex hd A = 6)
    (v : Basis (Fin 6) E (TraceFree E A)) {w : Fin 6 → TraceFree E A}
    (hw : ∀ i, (w i : A) = η (v i : A)) :
    ∃ U : Basis (Fin 6) E (Fin 6 → E), ∀ i, U i ∈ LinearMap.ker (system δ (connection v w)) := by
  obtain ⟨b,hb⟩ := horizontal_basis hd A hη hm ha (by rw [hs]; decide)
  refine ⟨b.map v.equivFun,fun i => ?_⟩
  rw [system_solution v hη hw,Basis.map_apply,LinearEquiv.symm_apply_apply,hb]

end Septic

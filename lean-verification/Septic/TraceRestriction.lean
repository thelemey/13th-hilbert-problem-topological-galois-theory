import Septic.TraceSystem
import Septic.ConstantTower

/-! Записка 42, §§1–2. След коммутирует с дифференцированием также
в ненормальном промежуточном поле. Получаем столбцы матрицы системы. -/
namespace Septic
open Module IntermediateField

section
variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra k M] [Algebra E M]
    [CharZero E] [IsGalois E M] [FiniteDimensional E M]
    {δ : Derivation k E E} {d : Derivation k M M} (hd : ExtendsDerivation δ d)
    (A : IntermediateField E M) [Algebra k A] {η : Derivation k A A}
    (hm : ExtendsDerivation η d)

include hd hm in
theorem trace_subfield (x : A) :
    δ (Algebra.trace E A x) = Algebra.trace E A (η x) := by
  have he := trace_derivation hd (algebraMap A M x)
  rw [hm x] at he
  change δ (Algebra.trace E M (x : M)) = Algebra.trace E M (η x : M) at he
  rw [trace_tower_multiplier,trace_tower_multiplier,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr finrank_pos.ne') he

include hd hm in
theorem connection_columns (v : Basis (Fin 6) E (TraceFree E A)) :
    ∃ w : Fin 6 → TraceFree E A, ∀ i, (w i : A) = η (v i : A) := by
  have hv (i : Fin 6) : η (v i : A) ∈ TraceFree E A := by
    rw [LinearMap.mem_ker,← trace_subfield hd A hm,LinearMap.mem_ker.mp (v i).property,map_zero]
  exact ⟨fun i => ⟨_,hv i⟩,fun _ => rfl⟩

end

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra k M] [Algebra E M]
    [CharZero E] [FiniteDimensional E M] [IsScalarTower k E M]
    {δ : Derivation k E E} {d : Derivation k M M}

theorem restrict_direction (hd : ExtendsDerivation δ d) (A : IntermediateField E M) :
    ∃ η : Derivation k A A, ExtendsDerivation δ η ∧ ExtendsDerivation η d := by
  letI : IsScalarTower k A M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : CharZero A := charZero_of_injective_algebraMap (algebraMap E A).injective
  obtain ⟨η,hη,_⟩ := unique_extension (M := A) δ
  obtain ⟨v,hv,_⟩ := unique_extension (M := M) η
  have he := (unique_extension (M := M) δ).unique (hη.trans hv) hd
  exact ⟨η,hη,he ▸ hv⟩

end Septic

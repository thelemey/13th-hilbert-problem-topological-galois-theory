import Septic.DiagramShifts
import Septic.DiagramBasis

/-! Записка 47. Сначала совмещаем матрицы по семи свободным
параметрам. Затем совмещаем правые координаты, сохраняя матрицу. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {A B U W : Form M} {x T : Label → M} {z : Row M}

theorem parameters_determine (h : DiagramAt x T A) (g : DiagramAt x T B)
    (σ : M ≃+* M) (he : ∀ i, σ (parameters A i) = parameters B i) :
    mapForm σ.toRingHom A = B := by
  have h₀ (i : Fin 3) : σ (A i 0) = B i 0 := by
    fin_cases i
    · exact he 0
    · exact he 1
    · exact he 2
  have h₁ (i : Fin 3) : σ (A i 1) = B i 1 := by
    fin_cases i
    · exact he 3
    · exact he 4
    · exact (congrArg σ h.fixed).trans ((map_one σ).trans g.fixed.symm)
  have ha : σ (chart A 0) = chart B 0 := he 6
  have hb : σ (chart A 1) = chart B 1 := he 5
  funext i l
  change σ (A i l) = B i l
  fin_cases l
  · exact h₀ _
  · exact h₁ _
  · change σ (A i 2) = B i 2
    rw [h.last,g.last,map_neg,map_add,map_mul,map_mul,h₀,h₁,ha,hb]

noncomputable abbrev branchBase (E : Type) [Field E] [Algebra E M] (A : Form M) :=
  (omitParameter E A 6)⟮-chart A 0⟯

theorem fixed_parameters (σ : M ≃ₐ[branchBase E A] M) (i : Label) :
    σ (parameters A i) = parameters A i := by
  let L := omitParameter E A 6
  by_cases hi : i = 6
  · subst i
    have hh : σ (-chart A 0) = -chart A 0 :=
      σ.commutes (⟨_,mem_adjoin_simple_self L (-chart A 0)⟩ : branchBase E A)
    rw [map_neg,neg_inj] at hh
    exact hh
  exact σ.commutes (algebraMap L (branchBase E A) (⟨_,omit_mem E A 6 i hi⟩ : L))

theorem DiagramAt.align [CharZero E] [CharZero M] [IsAlgClosed M]
    (h : DiagramAt x T A) (hi : AlgebraicIndependent E (parameters A))
    (hm : ∀ i, x i ∈ Set.range (algebraMap E M)) (hx : Function.Injective x)
    {t : Label → M} (ht : ∀ i, atPair A (x i) (t i) = 0) :
    ∃ σ : M ≃ₐ[branchBase E A] M, ∀ i, σ (t i) = T i := by
  let L := omitParameter E A 6
  let u (i : Label) : L := ⟨_,h.shift_mem (hm i)⟩
  have hu : Function.Injective u :=
    fun _ _ he => h.shift_injective hi hm hx (congrArg L.val he)
  have hp : Transcendental L (-chart A 0) := by
    intro he
    apply omitted_trans hi 6
    simpa using he.neg
  obtain ⟨σ,hσ⟩ := shift_conjugate hp hu
    (x := fun i => squareLabel A (x i) (t i)) (T := fun i => squareLabel A (x i) (T i))
    (fun i => h.square (column_nonzero hi (hm i)) (ht i))
    (fun i => h.square (column_nonzero hi (hm i)) (h.pairs i))
  refine ⟨σ,fun i => ?_⟩
  have hr : σ (ratioAt A (x i)) = ratioAt A (x i) :=
    σ.commutes (algebraMap L (branchBase E A)
      (⟨_,h.ratio_mem (hm i) 6 (by decide)⟩ : L))
  have hh := hσ i
  simp only [squareLabel,map_add,map_inv₀,map_div₀,map_ofNat,hr,add_left_inj,inv_inj] at hh
  exact hh

end Septic.Diagram

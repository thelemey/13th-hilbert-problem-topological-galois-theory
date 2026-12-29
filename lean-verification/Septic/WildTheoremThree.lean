import Septic.WildScanField

/-! Записка 56. Теорема 3. Устранение конечного семейства рациональных подстановок одной сменой базы над K(a). -/
namespace Septic.Wild
open Polynomial IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω M : Type} [Field K] [Field Ω] [Field M] [Algebra K Ω]
variable {a b c : Ω} {x : Label → Ω} [CharZero Ω] [IsAlgClosed Ω]

def Excludes (s : Scan K) (a b c : Ω) (x : Label → Ω) (E : IntermediateField K Ω)
    (π : A7 ≃* (labelField E x ≃ₐ[E] labelField E x)) : Prop :=
  let L := labelField E x
  let i := (algebraMap E L).comp (algebraMap K E)
  ∀ (V : ValuationSubring L) (A B C : E), A.val = a → B.val = b → C.val = c →
    s.Fits i V (algebraMap E L A) (algebraMap E L B) (algebraMap E L C) →
      (∀ g : A7, Preserves V (π g) → g = 1) ∧ ¬ ∀ g : A7, Preserves V (π g)

omit [CharZero Ω] in
theorem Scan.excludes {E : IntermediateField K Ω} {s : Scan K}
    (hs : s.SplitsIn a E) (hx : RootLabels a b c x)
    {π : A7 ≃* (labelField E x ≃ₐ[E] labelField E x)} (hπ : PermutesSeven π (labelIn E x)) :
    Excludes s a b c x E π := by
  unfold Excludes
  intro L i V A B C hA hB hC hv
  have hh : RootLabels (algebraMap E Ω A) (algebraMap E Ω B) (algebraMap E Ω C) x :=
    by change RootLabels A.val B.val C.val x;rw [hA,hB,hC];exact hx
  have hs' : s.SplitsIn (algebraMap L Ω (algebraMap E L A)) E :=
    by change s.SplitsIn A.val E;rw [hA];exact hs
  have he (g : A7) (h : Preserves V (π g)) : g = 1 :=
    s.trivial (Ω:=Ω) (i:=i) rfl hh.lift_K hs' hv (hπ g) h
  refine ⟨he,fun h => ?_⟩
  letI := simple_A7
  obtain ⟨g,hg⟩ := exists_ne (1 : A7)
  exact hg (he g (h g))

theorem theorem_three (hi : AlgebraicIndependent K ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg K Ω = 3) {ι : Type} [Finite ι] (s : ι → Scan K) :
    let D := Scan.field s a
    let B := orientedBase K a b c x
    let E := B ⊔ D.restrictScalars K
    let L := labelField E x
    FiniteDimensional K⟮a⟯ D ∧ 0 < extensionDegree B E ∧
    E ⊓ (septicField K a b c x).restrictScalars K = B ∧
    ∃ π : A7 ≃* (L ≃ₐ[E] L), PermutesSeven π (labelIn E x) ∧
      ∀ i, (s i).SplitsIn a E ∧ Excludes (s i) a b c x E π := by
  intro D B E L
  have ha : a ∈ B := coeff_le_oriented K a b c x (subset_adjoin K _ (Set.mem_range_self (0 : Fin 3)))
  obtain ⟨hf,π,hπ⟩ := axis_full hi hx ht (Scan.field_le s a b)
  refine ⟨Scan.field_finite s a,Scan.finite_join s a ha,hf,π,hπ,fun i => ?_⟩
  have hs := Scan.all_split s a E le_sup_right i
  exact ⟨hs,Scan.excludes hs hx hπ⟩

end Septic.Wild

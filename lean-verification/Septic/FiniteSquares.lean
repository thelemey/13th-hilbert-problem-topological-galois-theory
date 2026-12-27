import Septic.RadicalTrace

/-! Записка 43, лемма 3. Из попарно различных ненулевых квадратных
классов лишь конечное число становится квадратами в конечнопорождённом
расширении. Достаточно конечности относительного алгебраического замыкания. -/
namespace Septic
open IntermediateField

variable {F M ι : Type} [Field F] [Field M] [Algebra F M] [CharZero F]

theorem finite_square_classes (hfg : (⊤ : IntermediateField F M).FG)
    {a : ι → F} (hn : ∀ i, a i ≠ 0) (hd : ∀ i j, i ≠ j → ¬ IsSquare (a i * a j)) :
    Set.Finite {i | IsSquare (algebraMap F M (a i))} := by
  let S := {i | IsSquare (algebraMap F M (a i))}
  let L := algebraicClosure F M
  letI : FiniteDimensional F L := finite_constants hfg
  have he (i : S) : ∃ r : L, r*r = algebraMap F L (a i) := by
    obtain ⟨r,hr⟩ := i.property
    have ha : IsAlgebraic F r := IsAlgebraic.of_pow (n := 2) (by decide)
      (by rw [pow_two,← hr]; exact isAlgebraic_algebraMap _)
    exact ⟨⟨r,mem_algebraicClosure_iff.mpr ha⟩,Subtype.ext hr.symm⟩
  choose x hx using he
  have hi := radical_independent hx (fun i => hn i)
    (fun i j h => hd i j (fun he' => h (Subtype.ext he')))
  exact hi.finite

end Septic

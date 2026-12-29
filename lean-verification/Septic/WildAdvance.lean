import Septic.WildReady

/-! Записка 56. §4. Перенос данных места и вложения текущего поля на простое расширение. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω C M N : Type} [Field K] [Field Ω] [Field C] [Field M] [Field N]
    [Algebra K Ω] [Algebra C M] [Algebra C N]
    {j : M →+* Ω} {σ : A7 →* (M ≃ₐ[C] M)} {E : IntermediateField K Ω}
    {a b c y l : Ω} {x : Label → Ω} {S : Set Ω}

set_option maxHeartbeats 650000 in
theorem advance [Algebra M N] [IsScalarTower C M N] [FiniteDimensional C M]
    {V : ValuationSubring M} {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k (Resid V)] [CharP (Resid V) 17] {τ : A7 →* (Resid V ≃ₐ[k] Resid V)}
    {r : Label → M} {t q : M} {u : Resid V}
    (m : Model V σ τ) (hE : Inside j σ E)
    (hx : ∀ a, j (r a) = x a) (hr : ∀ g a, σ g (r a) = r (g • a))
    (ht : j t = l) (hl : Reduces V t 14) (hu : Reduces V q u) (hs : SimplePoles k u)
    (hS : ∀ d ∈ S, ∃ (w : M) (v : k), j w = d ∧ Reduces V w (algebraMap k (Resid V) v))
    (hp : j q ∈ E) {i : N →+* Ω} (he : ∀ a, i (algebraMap M N a) = j a)
    {w : N} (hw : w^17-w = algebraMap M N q) (hg : M⟮w⟯ = ⊤) :
    extensionDegree E (enlarge E (i w)) = 17 ∧ Ready (enlarge E (i w)) x l S (i w) := by
  letI := step_finite hw hg
  letI := FiniteDimensional.trans C M N
  obtain ⟨W,f,hv⟩ := extend_ring N V
  letI := f.toAlgebra
  letI : Algebra k (Resid W) := (f.comp (algebraMap k (Resid V))).toAlgebra
  letI : IsScalarTower k (Resid V) (Resid W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := charP_of_injective_algebraMap' (Resid V) (Resid W) 17
  obtain ⟨hm,_,_,β,γ,z,m',hz,hp',hβ,hβ',_,_⟩ :=
    m.extend (W:=W) (N:=N) (y:=w) (b:=q) hv hu (hE.lift hp) hs hw hg
  have hi : Irreducible (stepPoly q) := hm ▸ minpoly.irreducible (step_integral hw)
  refine ⟨hE.degree hp hi (show i w ^17-i w = j q by rw [← map_pow,← map_sub,hw,he]),C,N,inferInstance,inferInstance,inferInstance,inferInstance,
    i,W,k,inferInstance,inferInstance,inferInstance,inferInstance,β,γ,algebraMap M N ∘ r,
    algebraMap M N t,w,z,m',hE.next (i:=i) he hβ hβ',fun a => (he _).trans (hx a),
    ?_,(he _).trans ht,?_,rfl,hz,hp',?_⟩
  · intro g a
    change β g (algebraMap M N (r a)) = algebraMap M N (r (g • a))
    rw [hβ,hr]
  · have hh := hv.map hl
    rwa [map_ofNat] at hh
  intro d hd
  obtain ⟨a,v,ha,hv'⟩ := hS _ hd
  exact ⟨algebraMap M N a,v,(he _).trans ha,hv.map hv'⟩

end Septic.Wild

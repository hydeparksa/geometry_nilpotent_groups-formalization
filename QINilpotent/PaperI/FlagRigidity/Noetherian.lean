module

public import QINilpotent.Common.Polynomial.Determinant
public import QINilpotent.Common.Polynomial.Linear
public import Mathlib.RingTheory.Polynomial.Basic

/-! Polynomial tests on a finite-dimensional space have a finite subfamily with the same common zeros. This lets us isolate flags without any curve selection. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {ι κ δ : Type*}

open MvPolynomial

omit [FiniteDimensional ℝ E] in
theorem in_coordinates [Fintype ι] (b : Basis ι ℝ E) {f : E → ℝ} (h : PolynomialMap f) :
    ∃ p : MvPolynomial ι ℝ, ∀ x, eval (fun i => b.coord i x) p = f x := by
  induction h with
  | const c => exact ⟨C c,fun x => eval_C c⟩
  | add _ _ u v =>
    obtain ⟨p,hp⟩ := u
    obtain ⟨q,hq⟩ := v
    exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩
  | factor l _ ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨(∑ i, X i * C (l (b i))) * p,fun x => ?_⟩
    simp only [map_mul,hp,smul_eq_mul]
    congr 1
    have t := congrArg l (b.sum_repr x)
    simp only [map_sum,map_smul,smul_eq_mul] at t
    simpa only [map_sum,map_mul,eval_X,eval_C] using! t

theorem finite_tests (f : κ → E → ℝ) (h : ∀ i, PolynomialMap (f i)) :
    ∃ I : Set κ, I.Finite ∧ ∀ x, (∀ i ∈ I, f i x = 0) → ∀ i, f i x = 0 := by
  let b := Module.finBasis ℝ E
  let R := MvPolynomial (Fin (finrank ℝ E)) ℝ
  choose p hp using fun i => in_coordinates b (h i)
  obtain ⟨s,u,w⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R)
    (Set.range p)).mp (isNoetherian_def.mp inferInstance _)
  choose g hg using fun i : s => u i.property
  refine ⟨Set.range g,Set.finite_range _,?_⟩
  intro x z i
  let r : R →+* ℝ := eval (fun i => b.coord i x)
  have incl : Ideal.span (Set.range p) ≤ RingHom.ker r := by
    change Submodule.span R (Set.range p) ≤ _
    rw [w]
    apply Ideal.span_le.mpr
    intro q m
    let j : s := ⟨q,m⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,← show p (g j) = q from hg j]
    exact (hp (g j) x).trans (z _ ⟨j,rfl⟩)
  rw [← hp]
  exact RingHom.mem_ker.mp (incl (Ideal.subset_span (mem_range_self i)))

end QINilpotent.PaperI.Flag

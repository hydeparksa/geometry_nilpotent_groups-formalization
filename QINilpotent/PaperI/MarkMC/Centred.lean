module

public import QINilpotent.PaperI.MarkMC.Split

/-! The centred Maurer–Cartan equation with its quadratic defect retained, for use again in §17. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ)

noncomputable def twistDefect {e : ExpChart G L} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : L →ₗ[ℝ] H) (ξ : L →ₗ[ℝ] Values H E) (a b : L) :=
  ξ (e.ad a b) - push (bracket H (A a)) (ξ b) + push (bracket H (A b)) (ξ a)

omit [FiniteDimensional ℝ H] [IsProbabilityMeasure μ] in
theorem simple_sub (x y : H) (z : Hilbert μ) :
    simple (x-y) z = simple x z - simple y z := by
  apply LinearMap.ext
  intro f
  rw [simple_apply,map_sub,sub_smul,LinearMap.sub_apply,simple_apply,simple_apply]

include hS law h in
theorem MC.centred (a b : L) :
    let ξ := fluct.comp ψ
    ∃ r : Values H (Hilbert μ), Realises r (fun ω => ⁅rep (ξ a) ω,rep (ξ b) ω⁆) ∧
      ∀ f u, S.Smooth e u →
        ⟪ξ a f,S.D e b u⟫ - ⟪ξ b f,S.D e a u⟫ =
          ⟪twistDefect (e := e) (avg ψ) ξ a b f - fluct r f,u⟫ := by
  intro ξ
  obtain ⟨r,hr,he⟩ := h a b
  let q := r - lower (avg ψ a) (avg ψ b) (ξ a) (ξ b)
  have hq : Realises q (fun ω => ⁅rep (ξ a) ω,rep (ξ b) ω⁆) := quadratic_real hr
  have hm : mean μ q = avg ψ (e.ad a b) - ⁅avg ψ a,avg ψ b⁆ :=
    (Realises.bilinear (bracket H) hq).trans (h.curvature hS law a b).symm
  have hh : twistDefect (e := e) (avg ψ) ξ a b - fluct q = ψ (e.ad a b) - r := by
    rw [twistDefect,fluct_apply q,hm,simple_sub]
    unfold q lower
    rw [show ξ (e.ad a b) = ψ (e.ad a b) - simple (avg ψ (e.ad a b)) (ones μ) from rfl]
    abel
  refine ⟨q,hq,fun f u hu => ?_⟩
  rw [← LinearMap.sub_apply,hh,LinearMap.sub_apply,← he f u hu]
  exact congrArg₂ (· - ·) (fluct_pair hS law _ _ _ hu) (fluct_pair hS law _ _ _ hu)

end QINilpotent.PaperI.Mark

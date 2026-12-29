module

public import QINilpotent.PaperI.ScaleLimit.Composition

/-! Convergence propagates through a fixed horizontal word with varying parameters. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable (A : L →ₗ[ℝ] M) (b : F.LocallyBounded) (h : F.Sublinear Q e A)

include b h in
theorem word_limit {f : ℝ × L → L} (w : P.Word f) {I : Type*} {l : Filter I}
    {n : I → ℕ} (hn : Tendsto n l atTop) {u : I → L} {z : L} (hu : Tendsto u l (𝓝 z)) :
    ∃ a : M, MomentLimit μ l (fun i => F.scaled P Q (dy (n i)) (f (dy (n i),u i))) a := by
  induction w with
  | @ray x r hr =>
    let v (i : I) := r (u i) • x
    have hv : Tendsto (fun i => P.pr 0 (v i)) l (𝓝 (P.pr 0 (r z • x))) :=
      (P.pr 0).continuous_of_finiteDimensional.continuousAt.tendsto.comp
        (((hr.continuous.tendsto _).comp hu).smul_const _)
    have hh := (F.ray_limit Q e A b h _).comp (hn.prodMk hv)
    refine ⟨_,hh.congr ?_⟩
    refine Eventually.of_forall fun i => Filter.EventuallyEq.of_eq ?_
    change F.ray Q e (n i) (P.pr 0 (v i)) = F.scaled P Q _ (r (u i) • P.pr 0 x)
    rw [← F.scaled_ray P]
    simp only [v,map_smul]
  | join _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨c,hc⟩ := ik
    exact ⟨Q.prod 0 a c,F.scale_mul P Q (dy_small.comp hn)
      (Eventually.of_forall fun i => (dy_pos (n i)).ne') ha hc⟩

end Cocycle

end QINilpotent.PaperI.Scaling

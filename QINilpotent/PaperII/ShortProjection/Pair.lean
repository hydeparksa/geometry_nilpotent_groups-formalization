module

public import QINilpotent.PaperII.ShortTranslation.Bound
public import QINilpotent.PaperII.RowCriterion.Lipschitz

/-! Equality of the first two layers is preserved by graded homomorphisms, multiplication and inversion. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Flow
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {A : G →* G} {F : G → G} {C : ℝ}
    {b : V →ₗ[ℝ] V}

omit [IsIsometricSMul G G] [LocallyCompactSpace G] [FiniteDimensional ℝ L] in
theorem graded_layer (h : Graded e i e i A b) (j : ℕ) (x : L) :
    H.layer j (e.logHom e A h.cont x) = e.logHom e A h.cont (H.layer j x) := by
  have keep (k : ℕ) {y : L} (hy : y ∈ stratum e i k) :
      e.logHom e A h.cont y ∈ stratum e i k := by
    induction k generalizing y with
    | zero =>
      rw [stratum] at hy
      obtain ⟨v,rfl⟩ := hy
      rw [h.log]
      exact mem_first_stratum _ _ _
    | succ k ih =>
      rw [stratum] at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v,z,hz,rfl⟩ := hy
        rw [ExpChart.logHom_ad H.smooth H.smooth,h.log]
        exact mem_next_stratum _ (ih hz)
      | zero => simp
      | add x y _ _ u v => rw [map_add]; exact Submodule.add_mem _ u v
      | smul a x _ u => rw [map_smul]; exact Submodule.smul_mem _ _ u
  induction x using H.layer_induction with
  | mem k x hx =>
    by_cases hn : k = j
    · subst k
      rw [H.layer_eq hx,H.layer_eq (keep j hx)]
    rw [H.layer_zero hn hx,H.layer_zero hn (keep k hx),map_zero]
  | zero => simp
  | add x y a t => rw [map_add,map_add,map_add,map_add,a,t]

section
omit [IsIsometricSMul G G] [LocallyCompactSpace G]

theorem graded_pair (h : Graded e i e i A b) {x y : G} (t : pair H x = pair H y) :
    pair H (A x) = pair H (A y) := by
  have eq (z : G) : pair H (A z) =
      (b (pair H z).1,e.logHom e A h.cont (pair H z).2) := by
    refine Prod.ext (h.horizontal H H z) ?_
    simpa only [pair,e.logHom_apply,e.exp.apply_symm_apply] using! graded_layer H h 1
      (e.exp.symm z)
  rw [eq,eq,t]

theorem pair_inverse (x : G) : pair H x⁻¹ = (-(pair H x).1,-(pair H x).2) := by
  refine Prod.ext (H.horizontal.inv x) ?_
  have eq : e.exp.symm x⁻¹ = -e.exp.symm x := by
    apply e.exp.injective
    rw [e.exp.apply_symm_apply,e.neg,e.exp.apply_symm_apply]
  simp only [pair,eq,map_neg]

theorem split_pair (h : Graded e i e i A b) {x y : G} (t : pair H x = pair H y) :
    pair H ((A x)⁻¹ * x) = pair H ((A y)⁻¹ * y) := by
  rw [pair_mul,pair_mul,pair_inverse,pair_inverse,t,graded_pair H h t]

end

end QINilpotent.PaperII.Short

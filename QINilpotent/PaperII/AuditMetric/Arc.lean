module

public import QINilpotent.PaperII.Paths.Words
public import QINilpotent.PaperII.Carnot.Leaf

/-! Paper II §§1–2. Horizontal distance defined by absolutely continuous curves in exponential coordinates. Their velocities are measured in the given norm on the first stratum. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}


/-- An arc written in the logarithmic chart. The velocity is left trivialised. -/
structure Arc (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x y : G) (s : ℝ)
    (f : ℝ → L) (v : ℝ → V) : Prop where
  duration : 0 ≤ s
  ac : AbsolutelyContinuousOnInterval f 0 s
  speed : IntervalIntegrable (fun t => ‖v t‖) volume 0 s
  horizontal : ∀ᵐ t : ℝ, t ∈ Ioc 0 s → HasDerivAt f (e.psi (f t) (i (v t))) t
  start : e.exp (f 0) = x
  finish : e.exp (f s) = y

def costs (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x y : G) : Set ℝ :=
  {r | ∃ s f v, Arc e i x y s f v ∧ r = ∫ t in (0:ℝ)..s, ‖v t‖}

noncomputable def horizontalDist (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x y : G) :=
  sInf (costs e i x y)

def intrinsicLip (e : ExpChart G L) (i : V →ₗ[ℝ] L) (F : G → G) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x y, horizontalDist e i (F x) (F y) ≤ K * horizontalDist e i x y

def bilipschitz (e : ExpChart G L) (i : V →ₗ[ℝ] L) (F : G → G) : Prop :=
  intrinsicLip e i F ∧ ∃ K : ℝ, 0 < K ∧
    ∀ x y, horizontalDist e i x y ≤ K * horizontalDist e i (F x) (F y)

omit [IsTopologicalGroup G] in
theorem costs_nonneg {x y : G} {r : ℝ} (h : r ∈ costs e i x y) : 0 ≤ r := by
  obtain ⟨s,f,v,a,rfl⟩ := h
  exact intervalIntegral.integral_nonneg a.duration fun _ _ => norm_nonneg _

omit [IsTopologicalGroup G] in
theorem tangent_line (law : smoothLaw e) (x : G) (v : L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => e.exp.symm (x * e.exp (s • v)))
      (e.psi (e.exp.symm (x * e.exp (t • v))) v) t := by
  have sm : smooth e e.exp.symm := by
    simpa only [smooth,Homeomorph.symm_comp_self] using (contDiff_id (𝕜 := ℝ) (E := L) (n := ∞))
  simpa only [ExpChart.psi,ExpChart.product,e.exp.apply_symm_apply,field,gradient] using
    field_line law sm x v t

omit [IsTopologicalGroup G] in
theorem chain (law : smoothLaw e) {u : G → ℝ} (hu : smooth e u) {f : ℝ → L}
    {v : L} {t : ℝ} (h : HasDerivAt f (e.psi (f t) v) t) :
    HasDerivAt ((u ∘ e.exp) ∘ f) (field e v u (e.exp (f t))) t := by
  have line := tangent_line law (e.exp (f t)) v 0
  simp only [zero_smul,e.zero,mul_one,e.exp.symm_apply_apply] at line
  have du := (ContDiff.differentiable hu (by simp) (f t)).hasFDerivAt
  have du' : HasFDerivAt (u ∘ e.exp) (fderiv ℝ (u ∘ e.exp) (f t))
      (e.exp.symm (e.exp (f t) * e.exp ((0:ℝ) • v))) := by simpa [e.zero] using du
  have d := du'.comp_hasDerivAt 0 line
  simp only [Function.comp_def,e.exp.apply_symm_apply] at d
  rw [← d.unique (field_zero law hu _ _)]
  exact du.comp_hasDerivAt t h

end QINilpotent.PaperII.Audit

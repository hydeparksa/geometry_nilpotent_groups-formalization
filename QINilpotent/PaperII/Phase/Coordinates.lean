module

public import QINilpotent.PaperII.Phase.Chain

/-! Induct on homogeneous degree, then take the finite
union over the coordinates of the logarithm in each layer.
The resulting functions separate points whenever the given map does. -/
@[expose] public section
namespace QINilpotent.PaperII.Phase
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open scoped ComplexConjugate

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    {J : V →L[ℝ] V} {s : Set ℂ} {f : ℂ → G} {k : ℝ≥0} {p : L → ℝ}
    {x : ℂ} {ι : Type*} {a b : ℕ}

theorem homogeneous (H : Stratified e D i c) (l : LipschitzWith k f)
    (j : ∀ v, J (J v) = -v) (d : Signed J (H.horizontal.p ∘ f) s)
    (t : ContDiff ℝ ∞ p) (h : Scales e D a b p) (n : ℕ) (lt : a < b+n) :
    Good s (component e f p) := by
  induction n generalizing p b with
  | zero =>
    have w : component e f p = fun _ => 0 := by
      funext x
      simp only [component,h.zero t.continuous (by omega),ofReal_zero]
    rw [w]
    exact good_zero s
  | succ n ih =>
    let B := finBasis ℝ V
    have r : LocallyLipschitz (component e f p) :=
      ofRealCLM.lipschitzWith.locallyLipschitz.comp (regular H l t)
    refine step r ?_ ?_ (chain_defect H l t B d)
    · intro m
      have q := h.left H.smooth t (v := i (B m)) (j := 0)
        (fun _ z => by simpa using H.linear_first z (B m))
      exact ih (smooth_leftDeriv H.smooth t _) q (by omega)
    intro m
    obtain ⟨_,u⟩ := H.horizontal.proj_lip
    exact d.split j (u.comp l).locallyLipschitz _

theorem layer (H : Stratified e D i c) (l : LipschitzWith k f)
    (j : ∀ v, J (J v) = -v) (d : Signed J (H.horizontal.p ∘ f) s) (n : ℕ) :
    Detected s (fun z => H.layer n (e.exp.symm (f z))) := by
  let B := finBasis ℝ L
  let p (m : Fin (finrank ℝ L)) := (B.coord m).comp (H.layer n)
  have h (m) : Scales e D (n+1) 0 (p m) := by
    intro r hr x
    simp only [p,LinearMap.comp_apply,H.layer_scale _ hr,map_smul,pow_zero,one_smul]
  have b (m) : Detected s (component e f (p m)) :=
    (homogeneous H l j d (p m).toContinuousLinearMap.contDiff (h m) (n+2) (by omega)).tracked.2
  apply Detected.family b
  intro x y w
  exact B.ext_elem fun m => ofReal_injective (w m)

theorem detect (H : Stratified e D i c) (l : LipschitzWith k f)
    (j : ∀ v, J (J v) = -v) (d : Signed J (H.horizontal.p ∘ f) s) : Detected s f := by
  apply Detected.family (fun n : Fin (c+1) => layer H l j d n)
  intro x y w
  apply e.exp.symm.injective
  rw [← Forms.layer_sum H (e.exp.symm (f x)),← Forms.layer_sum H (e.exp.symm (f y))]
  exact Finset.sum_congr rfl fun n h => w ⟨n,Finset.mem_range.mp h⟩

end QINilpotent.PaperII.Phase

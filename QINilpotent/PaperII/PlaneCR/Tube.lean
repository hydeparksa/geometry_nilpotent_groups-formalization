module

public import QINilpotent.PaperII.PlaneCR.Translation

/-! A compactly supported test can be moved through a whole
closed disc of parameters while remaining inside the open target.
The radius depends only on the support and the chosen plane. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneCR
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Graph
open Complex

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {x y : G} {z u : ℂ} {s U W K : Set G} {R : ℝ} {a : G → ℝ}

def Room (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (U W : Set G) (R : ℝ) : Prop :=
  ∀ x ∈ U, ∀ z ∈ closedBall (0:ℂ) R, sheet e i T x z ∈ W

theorem action_cont (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V) :
    Continuous (Function.uncurry (sheet e i T)) :=
  continuous_fst.mul (e.exp.continuous.comp
    (i.continuous_of_finiteDimensional.comp (T.continuous.comp continuous_snd)))

theorem room (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (o : IsOpen W) (k : IsCompact K) (s : K ⊆ W) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ R : ℝ, 0 < R ∧ Room e i T U W R := by
  obtain ⟨U,B,u,b,h,t,q⟩ := generalized_tube_lemma k (isCompact_singleton (x := (0:ℂ)))
    (o.preimage (action_cont e i T)) (by
      rintro ⟨x,z⟩ ⟨m,n⟩
      change z = 0 at n
      change sheet e i T x z ∈ W
      rw [n,zero]
      exact s m)
  obtain ⟨R,p,d⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (b.mem_nhds (singleton_subset_iff.mp t))
  exact ⟨U,u,h,R,p,fun x a z r => q (show (x,z) ∈ U ×ˢ B from ⟨a,d r⟩)⟩

omit [FiniteDimensional ℝ V] in
theorem Room.slide_support (h : Room e i T U W R) (p : Flat e i T) (law : smoothLaw e)
    (φ : Test e U) (t : z ∈ closedBall (0:ℂ) R) :
    tsupport (slide e i T φ.val z) ⊆ W := by
  intro x m
  have a := tsupport_comp_subset_preimage φ.val
    (f := fun x => sheet e i T x (-z)) (continuous_id.mul continuous_const) m
  have b := h _ (test_support φ a) z t
  rwa [add p law,neg_add_cancel,zero] at b

omit [FiniteDimensional ℝ V] in
noncomputable def Room.test (h : Room e i T U W R) (p : Flat e i T) (law : smoothLaw e)
    (φ : Test e U) (t : z ∈ closedBall (0:ℂ) R) : Test e W :=
  ⟨slide e i T φ.val z,slide_smooth law (test_smooth φ) i T z,
    (test_compact φ).comp_homeomorph (Homeomorph.mulRight _),
    h.slide_support p law φ t⟩

end QINilpotent.PaperII.PlaneCR

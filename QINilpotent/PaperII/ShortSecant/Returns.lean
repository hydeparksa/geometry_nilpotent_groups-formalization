module

public import QINilpotent.PaperII.ShortSecant.Line

/-! Simultaneous recurrence to an equality set of two inverse branches follows from Steinhaus on its compact projections. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Weak Stratified Fibres Admissible Graph
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}
variable {s : Set G} {x : G} {v : V} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {b : G → A}
variable {ρ : ℕ → ℝ} {w : ℕ → G}

omit [IsIsometricSMul G G] in
theorem returns (μ : Measure G) [IsHaarMeasure μ] {a : ℕ → G}
    (t : Tendsto a atTop (𝓝 1)) (h : MeasurableSet s) :
    ∀ᵐ y ∂μ, ∀ N : ℕ, y ∈ s → ∃ n ≥ N, y * a n ∈ s := by
  refine ae_all_iff.mpr fun N => ?_
  let U := {y ∈ s | ∀ n ≥ N, y * a n ∉ s}
  have m : MeasurableSet U := by
    change MeasurableSet (s ∩ {y | ∀ n ≥ N, y * a n ∉ s})
    refine h.inter ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      (h.preimage (continuous_id.mul (continuous_const (y := a n))).measurable).compl
  have n : μ U = 0 := by
    by_contra v
    have q : 0 < μ U⁻¹ := pos_iff_ne_zero.mpr (mt (measure_inv_null μ).mp v)
    obtain ⟨n,f,g⟩ := ((eventually_ge_atTop N).and
      (t.eventually (div_mem_nhds_one_of_haar_pos μ U⁻¹ m.inv q))).exists
    obtain ⟨z,u,w,k,e⟩ := Set.mem_div.mp g
    apply (show z⁻¹ ∈ U from u).2 n f
    rw [← e,div_eq_mul_inv,inv_mul_cancel_left]
    exact (show w⁻¹ ∈ U from k).1
  have q : ∀ᵐ y ∂μ, y ∉ U := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using n
  filter_upwards [q] with y b p
  by_contra! a
  exact b ⟨p,a⟩

omit [IsIsometricSMul G G] in
theorem simultaneous (e : ExpChart G L) (μ : Measure G) [IsHaarMeasure μ]
    {a : ℕ → G} (t : Tendsto a atTop (𝓝 1)) (l : Continuous F) (b : Continuous m) :
    ∀ᵐ y ∂μ, ∀ x x', F x = y → F x' = y → m x = m x' →
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ z z', dist z x < ε ∧ dist z' x' < ε ∧
        F z = y * a n ∧ F z' = y * a n ∧ m z = m z' := by
  let I := domains e
  have : Countable I := (domains_countable e).to_subtype
  let E := {p : G × G | F p.1 = F p.2 ∧ m p.1 = m p.2}
  have closed : IsClosed E :=
    (isClosed_eq (l.comp continuous_fst) (l.comp continuous_snd)).inter
      (isClosed_eq (b.comp continuous_fst) (b.comp continuous_snd))
  let C (i j : I) := (F ∘ Prod.fst) '' ((closure i.val ×ˢ closure j.val) ∩ E)
  have k (i j : I) : IsCompact (C i j) :=
    (((domain i.property).2.1.prod (domain j.property).2.1).inter_right closed).image
      (l.comp continuous_fst)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    returns μ t (k i j).measurableSet] with y hy x x' f f' g ε p N
  obtain ⟨U,u,c,d⟩ := refine_domain e (ball_mem_nhds x p)
  obtain ⟨W,w,c',d'⟩ := refine_domain e (ball_mem_nhds x' p)
  obtain ⟨n,r,⟨z,z'⟩,⟨⟨q,q'⟩,h,h'⟩,a⟩ := hy ⟨U,u⟩ ⟨W,w⟩ N
    ⟨(x,x'),⟨⟨subset_closure c,subset_closure c'⟩,f.trans f'.symm,g⟩,f⟩
  exact ⟨n,r,z,z',mem_ball.mp (d q),mem_ball.mp (d' q'),a,h.symm.trans a,h'⟩

end QINilpotent.PaperII.Short

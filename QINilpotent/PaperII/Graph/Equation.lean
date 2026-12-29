module

public import QINilpotent.PaperII.Graph.Probe

/-! The rank-one identity on an arbitrary horizontal flat.
Lemma mult:leaf can be applied before choosing the two test directions. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {v w u : V} {J : V →L[ℝ] V} {x : G} {ξ η : V →L[ℝ] ℝ}
    {B : G ≃ G} {k l : ℝ≥0} {A : V →ₗ[ℝ] V}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsHaarMeasure μ] [SecondCountableTopology G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E →L[ℝ] V}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsAddHaarMeasure ν] {β : E → ℝ} {a : G → ℝ}
    {Φ : Submodule ℝ V → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weighted_one {f : E → V} {s : E} (h : finrank ℝ (plane f s) ≤ 1)
    (Φ : Submodule ℝ V → ℝ) (η : V →L[ℝ] ℝ) (t : E) :
    weighted f Φ (cov η) s (fun _ => t) = probe Φ η (fderiv ℝ f s t) := by
  rw [weighted_eq Φ _ _ h,weightedMinor,imageSpan,Function.comp_def,range_const]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem wedge_one {f : E → V} {r : E} (h : finrank ℝ (plane f r) ≤ 1)
    (Φ : Submodule ℝ V → ℝ) (η : V →L[ℝ] ℝ) (ξ : E →L[ℝ] ℝ) (s t : E) :
    wedge ξ (weighted f Φ (cov η) r) ![s,t] =
    ξ s * probe Φ η (fderiv ℝ f r t) - ξ t * probe Φ η (fderiv ℝ f r s) := by
  rw [wedge_apply,Fin.sum_univ_two]
  change (-1 : ℤ)^0 • (ξ s * weighted f Φ (cov η) r (fun _ => t)) +
    (-1 : ℤ)^1 • (ξ t * weighted f Φ (cov η) r (fun _ => s)) = _
  rw [weighted_one h,weighted_one h]
  simp [sub_eq_add_neg]

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
def Thin (P : Horizontal e D V) (J : V →L[ℝ] V) (T : E →L[ℝ] V) :=
  ∀ a ∈ fullGroup P, ∃ v, ∀ t, J (a (T t)) ∈ Submodule.span ℝ ({v} : Set V)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] in
theorem Flat.rank (p : Flat e i T) (h : Thin H.horizontal J T)
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm) {s : E}
    (m : blockAt H.horizontal B (sheet e i T x s) A)
    (dx : DifferentiableAt ℝ (project H B J T x) s) :
    finrank ℝ (plane (project H B J T x) s) ≤ 1 := by
  let a := LinearEquiv.ofBijective A (H.block_equiv hf hi m).1
  obtain ⟨v,q⟩ := h a (blockAt.mem_fullGroup m hf hi)
  have le : plane (project H B J T x) s ≤ Submodule.span ℝ ({v} : Set V) := by
    rintro _ ⟨t,rfl⟩
    exact (p.block hf m dx t).symm ▸ q t
  refine (Submodule.finrank_mono le).trans ?_
  by_cases z : v = 0
  · rw [Submodule.span_singleton_eq_bot.mpr z,finrank_bot]; exact Nat.zero_le _
  exact (finrank_span_singleton z).le

theorem Flat.equation [MeasurableSpace V] [BorelSpace V] (p : Flat e i T)
    (h : Thin H.horizontal J T) (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (w : Weight 1 Φ) (η : V →L[ℝ] ℝ) (s t : E) (φ : Kernel e) :
    (∫ x, Weak.field e (i (T s)) φ.val x * reading H B J Φ η (T t) x ∂μ) =
      ∫ x, Weak.field e (i (T t)) φ.val x * reading H B J Φ η (T s) x ∂μ := by
  let ν := Measure.addHaar (G := E)
  refine p.transfer_eq (ν := ν) H (reading_local H hf J w η _) (reading_local H hf J w η _)
    s t ?_ φ
  filter_upwards [sheet_ae (ν := ν) (e := e) (i := i) (T := T) (H.ae_block μ hf)] with x hx
  obtain ⟨_,lp⟩ := p.project_lip H hf J x
  have reg := hx.and (lp.ae_differentiableAt (μ := ν))
  have rk : ∀ᵐ r ∂ν, finrank ℝ (plane (project H B J T x) r) ≤ 1 := by
    filter_upwards [reg] with r hr
    obtain ⟨⟨A,m⟩,dr⟩ := hr
    exact p.rank h hf hi m dr
  intro ψ hc hs
  refine Eq.trans (integral_congr_ae ?_) (mult_leaf_one lp rk w (cov η) ψ hc hs ![s,t])
  filter_upwards [reg,rk] with r hr rr
  obtain ⟨⟨A,m⟩,dr⟩ := hr
  rw [wedge_one rr,p.block hf m dr,p.block hf m dr,reading_eq hf m,reading_eq hf m]

end QINilpotent.PaperII.Graph

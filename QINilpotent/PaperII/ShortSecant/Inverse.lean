module

public import QINilpotent.PaperII.ShortWeights.Derivative

/-! Secants over a horizontal line are asymptotic to the line given by the inverse of the horizontal block. The radial lower bound suffices. -/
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

noncomputable def zoomBack (D : Dilations G) (x y : G) (r : ℝ) :=
  (D.δ r).symm (x⁻¹*y)

omit [IsIsometricSMul G G] [LocallyCompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] in
theorem zoom_back (D : Dilations G) (x y : G) (r : ℝ) :
    x * D.δ r (zoomBack D x y r) = y := by simp [zoomBack]

omit [FiniteDimensional ℝ V] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] in
theorem inverse_secant (H : Stratified e D i c) (l : LocallyLipschitz F)
    (h : pansuAt D F x) (q : signed e D F x ≠ 0)
    (p : Tendsto ρ atTop (𝓝[>] 0)) (t : Tendsto w atTop (𝓝 x))
    (a : ∀ n, F (w n) = F x * e.exp (ρ n • i v)) :
    Tendsto (fun n => zoomBack D x (w n) (ρ n)) atTop (𝓝 (e.exp (i (back H F x v)))) := by
  let u := fun n => zoomBack D x (w n) (ρ n)
  let Y := e.exp (i v)
  obtain ⟨b,r,hb,hr,k⟩ := red_center l h q
  have eq (n) (hn : 0 < ρ n) : F (w n) = F x * D.δ (ρ n) Y := by
    rw [a,H.scale hn,map_smul i]
  have bd : ∀ᶠ n in atTop, u n ∈ closedBall 1 (dist Y 1 / b) := by
    filter_upwards [t (ball_mem_nhds x hr),p.eventually self_mem_nhdsWithin] with n m hn
    have d := k (w n) (mem_ball.mp m)
    have z := dist_zoom D x (u n) (show 0 < ρ n from hn)
    rw [zoom_back] at z
    rw [eq n hn,dist_zoom D _ _ hn,z,mul_left_comm b] at d
    rw [mem_closedBall,le_div_iff₀ hb,mul_comm]
    exact le_of_mul_le_mul_left d hn
  obtain ⟨A,uA,tA⟩ := h
  have cl := tendstoLocallyUniformly_iff_forall_isCompact.mp (uA.locally_uniform l) _
    (compact_ball_one D (dist Y 1 / b))
  have g : Tendsto (fun n => A (u n)) atTop (𝓝 Y) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [bd,p.eventually self_mem_nhdsWithin,
      p.eventually (Metric.tendstoUniformlyOn_iff.mp cl ε hε)] with n m hn f
    have y := f (u n) m
    rw [rescale,zoom_back,eq n hn,inv_mul_cancel_left,MulEquiv.symm_apply_apply] at y
    exact y
  let E := (pansu e D F x).toLinearMap.equivOfDetNeZero q
  let κ := fun y => e.exp (E.symm (e.exp.symm y))
  have d : Continuous κ := e.exp.continuous.comp
    (E.symm.toLinearMap.continuous_of_finiteDimensional.comp e.exp.symm.continuous)
  have st (z : G) : κ (A z) = z := by
    have hx : e.exp.symm (A z) = E (e.exp.symm z) := by
      change _ = pansu e D F x _
      rw [uA.pansu_eq tA,e.logHom_apply,e.exp.apply_symm_apply]
    unfold κ
    rw [hx,E.symm_apply_apply,e.exp.apply_symm_apply]
  have yt : κ Y = e.exp (i (back H F x v)) := by
    apply congrArg e.exp
    apply E.injective
    rw [E.apply_symm_apply,e.exp.symm_apply_apply]
    change i v = pansu e D F x _
    rw [← H.block_incl l,block_back H l q]
  simpa only [Function.comp_def,st,yt,u] using! (d.tendsto Y).comp g

end QINilpotent.PaperII.Short

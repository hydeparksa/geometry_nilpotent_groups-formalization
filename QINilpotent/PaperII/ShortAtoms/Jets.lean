module

public import QINilpotent.PaperII.ShortAtoms.Shifts

/-! Parameters on a level. At nonzero mass every permitted reading is stationary along the chosen line. A coefficient determined by these readings and their derivatives can therefore be cancelled before summation. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Area Crossing Graph Stratified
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
variable {ι : Type*} {a : ι → G → ℂ} {p : ι → Prop} {b f g : G → ℂ}
    {y x : G} {h : AreaMap H μ F univ}

noncomputable def jets (H : Stratified e D i c) (F : G → G) (T : ℂ →L[ℝ] V)
    (a : ι → G → ℂ) (j : ι) (x : G) := relativeD H F (a j) x (T 1)

def Controlled (H : Stratified e D i c) (μ : Measure G) (F : G → G) (T : ℂ →L[ℝ] V)
    (a : ι → G → ℂ) (p : ι → Prop) (f : G → ℂ) :=
  ∀ᵐ y ∂μ, (∀ x, F x = y → (∀ j, p j → jets H F T a j x = 0) → f x = 0) ∧
    ∀ x z, F x = y → F z = y → Level a p x z → Level (jets H F T a) p x z → f x = f z

variable [Countable ι]

theorem AreaMap.equal_jets (h : AreaMap H μ F univ) (t : Flat e i T) (s : Splits T)
    (d : ∀ j, LocallyLipschitz (a j)) :
    ∀ᵐ y ∂μ, ∀ x z, F x = y → F z = y → Level a p x z → Level (jets H F T a) p x z := by
  filter_upwards [ae_all_iff.mpr fun j => h.equal_relative t s (d j) (T 1)]
    with y q x z u v g j m using q j x z u v (g j m)

theorem Readings.silent (b₀ : Readings μ e i D F T n b a p) (h : AreaMap H μ F univ)
    (t : Flat e i T) (s : Splits T) (d : ∀ j, LocallyLipschitz (a j)) :
    ∀ᵐ y ∂μ, ∀ x, F x = y → aggregate e D F b a p x y ≠ 0 →
      ∀ j, p j → jets H F T a j x = 0 := by
  have v := h.avoid ((ae_all_iff.mpr fun j => h.secants t s (d j) (T 1)).mono fun _ q _ => q)
  filter_upwards [b₀.repeat_level h,h.equal_jets (p := p) t s d,v]
    with y r q c x ux nz
  obtain ⟨ρ,w,l,g⟩ := r x nz
  have f : Tendsto (F ∘ w) atTop (𝓝 y) := by
    have d := (e.exp.continuous.tendsto _).comp
      ((l.mono_right nhdsWithin_le_nhds).smul_const (i (T 1)))
    rw [zero_smul,e.zero] at d
    have b := d.const_mul y
    rw [mul_one] at b
    exact b.congr' (Eventually.of_forall fun j => (g j).1.symm)
  obtain ⟨z,u,k,m,a₀⟩ := h.compact_lift f
  have w₀ : Level a p z x := by
    intro j i
    exact tendsto_nhds_unique (((d j).continuous.tendsto _).comp a₀)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((g (k n)).2 j i).symm))
  intro j hj
  rw [← q z x u ux w₀ j hj]
  have z₀ := c z (mem_univ _) u j (ρ ∘ k) _ (l.comp m.tendsto_atTop) a₀
    (by rw [u];exact fun n => (g (k n)).1)
  exact tendsto_nhds_unique z₀ (tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
    dsimp only [Function.comp_apply]
    rw [(g (k n)).2 j hj,w₀ j hj,sub_self,smul_zero]))

theorem Readings.cancel (b₀ : Readings μ e i D F T n b a p) (h : AreaMap H μ F univ)
    (t : Flat e i T) (s : Splits T) (d : ∀ j, LocallyLipschitz (a j))
    (q : Controlled H μ F T a p f) :
    mass e D F (fun x => b x * f x) =ᵐ[μ] 0 := by
  filter_upwards [h.finite,b₀.silent h t s d,h.equal_jets (p := p) t s d,q]
    with y m z r k
  exact cancel_fibre (a := a) (p := p) m
    (fun x u w v e => k.2 x w u v e (r x w u v e))
    (fun x u a => k.1 x u (z x u a))

end QINilpotent.PaperII.Short

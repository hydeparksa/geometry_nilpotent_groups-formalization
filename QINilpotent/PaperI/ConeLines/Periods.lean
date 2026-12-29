module

public import QINilpotent.PaperI.ConeLines.Parallel

/-! A vanishing normalised derivative at the identity kills the common slope. The normal-closure theorem of Paper II then gives all required periods. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [IsIsometricSMul G G] {K : ℝ≥0}
    [MeasurableSpace G] [BorelSpace G] {ρ : Measure G}
    [IsFiniteMeasureOnCompacts ρ] [IsMulRightInvariant ρ] [IsOpenPosMeasure ρ]
    {law : smoothLaw e}

def Flat (D : Dilations G) (f : G → ℝ) : Prop :=
  f 1 = 0 ∧ ∀ x, Tendsto (fun r : ℝ => r⁻¹ • f (D.δ r x)) (𝓝[>] 0) (𝓝 0)

theorem power_period {f : C(G, ℝ)} (hf : LipschitzWith K f) (zero : Flat D f)
    (v : V) (h : Power (horizontal law univ P.incl v) (regular ρ e univ f))
    (x : G) (s : ℝ) : f (x * P.lift (s • v)) = f x := by
  have a (r : ℝ) (p : 0 < r) (y : G) :
      f (y * D.δ r (P.lift v)) - f y = r • (f (y * P.lift v) - f y) := by
    rw [Horizontal.lift,P.dilate p,map_smul]
    exact power_affine hf v h y r
  have unit (r : ℝ) (p : 0 < r) : f (D.δ r (P.lift v)) = r • f (P.lift v) := by
    simpa [zero.1] using a r p 1
  have z : f (P.lift v) = 0 := by
    refine tendsto_nhds_unique tendsto_const_nhds ((zero.2 (P.lift v)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have p : 0 < r := hr
    rw [unit r p,inv_smul_smul₀ p.ne']
  have d := line_constant hf (P.lift v) a (by intro r p; rw [unit r p,z,smul_zero]) x
  have w := power_affine hf v h x s
  rw [d,sub_self,smul_zero] at w
  rw [Horizontal.lift,map_smul]
  exact sub_eq_zero.mp w

theorem power_normal {f : C(G, ℝ)} (T : Triangular e)
    (hf : LipschitzWith K f) (zero : Flat D f) (v : V)
    (h : Power (horizontal law univ P.incl v) (regular ρ e univ f))
    {y : G} (hy : y ∈ P.I (ℝ ∙ v)) (x : G) : f (x*y) = f x := by
  refine scalar_normal T hf (P := P) (E := ℝ ∙ v) ?_ hy x
  intro b hb r g
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [smul_smul]
  exact power_period hf zero v h g _

end QINilpotent.PaperI.Cones

module

public import QINilpotent.PaperII.LocalDegree.Tangent

/-! A centred window has density equal to the sign of the
Jacobian at its regular centre. In particular this is a pointwise
degree computation and needs no differentiation of the Jacobian. -/
@[expose] public section
namespace QINilpotent.PaperII.LocalDegree
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Degree Crossing

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ}
    {A : G →* G} {χ η : Kernel e}

include H in
theorem identify (l : LocallyLipschitz F) (z : Window F U W)
    (k : Fits F U W x) (m : pansuAt D F x) (j : signed e D F x ≠ 0)
    (h : Constant μ F (signed e D F) U W d) :
    d = sign (signed e D F x) := by
  obtain ⟨A,m,b⟩ := m
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  let η := φ.test
  obtain ⟨χ,p,eχ⟩ := LocalDegree.plateau m b j k η
  have t := at_tangent H μ l m b j p
  have u := contract D (z.source.mem_nhds k.source) (test_compact χ).isCompact
  have w := contract D (z.target.mem_nhds k.target) (test_compact η).isCompact
  obtain ⟨r,⟨⟨eq,a⟩,s⟩,hr⟩ := (((t.and u).and w).and eventually_mem_nhdsWithin).exists
  have q := scale_test h l.continuous z.source x hr η.val (test_cont η) (test_compact η) s
  have mass : (∫ y, η.val y ∂μ) = 1 := φ.mass
  rw [mass,mul_one] at q eq
  refine q.symm.trans (Eq.trans (integral_congr_ae ?_) eq)
  filter_upwards [rescale_jacobian H μ l x hr] with y hy
  rw [hy]
  by_cases n : x * D.δ r y ∈ U
  · rw [indicator_of_mem n]
    by_cases v : PaperII.rescale D F x r y ∈ tsupport η.val
    · rw [eχ r hr y n v,one_mul]
    rw [image_eq_zero_of_notMem_tsupport v,zero_mul,mul_zero]
  have v : y ∉ tsupport χ.val := fun h => n (a ⟨y,h,rfl⟩)
  rw [indicator_of_notMem n,image_eq_zero_of_notMem_tsupport v,zero_mul,mul_zero]

include H in
theorem centred (l : LocallyLipschitz F) (z : Window F U W)
    (k : Fits F U W x) (m : pansuAt D F x) (j : signed e D F x ≠ 0) :
    Constant μ F (signed e D F) U W (sign (signed e D F x)) := by
  have a := Counts.of_law (Law.all H μ l)
  rw [indicator_univ] at a
  obtain ⟨d,h⟩ := a z
  exact identify H l z k m j h ▸ h

end QINilpotent.PaperII.LocalDegree

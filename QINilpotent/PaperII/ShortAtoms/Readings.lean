module

public import QINilpotent.PaperII.ShortAtoms.Difference
public import QINilpotent.PaperII.ShortSecant.Equality

/-! A common order of vanishing for the monomials controls arbitrary functions of the readings. Neither boundedness nor measurability of these extra functions is needed. -/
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

def PolynomialWeight (μ : Measure G) (e : ExpChart G L) (i : V →ₗ[ℝ] L) (D : Dilations G)
    (F : G → G) (T : ℂ →L[ℝ] V) (n : ℕ) (b : G → ℂ) :=
  PlanePoly μ e i T n (mass e D F b)

def Readings (μ : Measure G) (e : ExpChart G L) (i : V →ₗ[ℝ] L) (D : Dilations G)
    (F : G → G) (T : ℂ →L[ℝ] V) (n : ℕ) (b : G → ℂ) (a : ι → G → ℂ) (p : ι → Prop) :=
  ∀ l : List ι, (∀ j ∈ l, p j) → PolynomialWeight μ e i D F T n (fun x => b x * mon a l x)

theorem AreaMap.string (h : AreaMap H μ F univ) (T : ℂ →L[ℝ] V) (u z : ℂ) (n : ℕ) :
    ∀ᵐ y ∂μ, FiniteString F (Graph.sheet e i T y) u z n := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ => Short.sheet_ae h.finite e i T (z+k • u)]
    with y a k _ using a k

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem AreaMap.mass_congr (h : AreaMap H μ F univ) (q : f =ᵐ[μ] g) :
    mass e D F f =ᵐ[μ] mass e D F g := by
  filter_upwards [h.avoid (q.mono fun _ a _ => a)] with y a
  exact Short.mass_congr (fun _ hx => a _ (mem_univ _) hx)

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [SecondCountableTopology G] [IsTopologicalGroup G] [BorelSpace G] [LocallyCompactSpace G]
    [IsHaarMeasure μ] in
theorem PolynomialWeight.zero (μ : Measure G) (e : ExpChart G L) (i : V →ₗ[ℝ] L) (D : Dilations G)
    (F : G → G) (T : ℂ →L[ℝ] V) (n : ℕ) : PolynomialWeight μ e i D F T n (fun _ => 0) := by
  have t : mass e D F (fun _ => 0) = 0 := funext fun _ => mass_zero (fun _ _ => rfl)
  rw [PolynomialWeight,t]
  exact PlanePoly.zero μ e i T n

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem PolynomialWeight.congr (b : PolynomialWeight μ e i D F T n f)
    (h : AreaMap H μ F univ) (q : f =ᵐ[μ] g) : PolynomialWeight μ e i D F T n g :=
  PlanePoly.congr b (h.mass_congr q)

theorem PolynomialWeight.add (b : PolynomialWeight μ e i D F T n f)
    (h : AreaMap H μ F univ) (q : PolynomialWeight μ e i D F T n g) :
    PolynomialWeight μ e i D F T n (fun x => f x + g x) := by
  intro u z
  filter_upwards [b u z,q u z,h.string T u z n] with y c t w
  exact (FiniteString.add (e := e) (D := D) (f := f) (g := g) w).trans <|
    (congrArg₂ (· + ·) c t).trans (zero_add _)

variable [Countable ι]

theorem Readings.string (b₀ : Readings μ e i D F T n b a p) (h : AreaMap H μ F univ) (u z : ℂ) :
    ∀ᵐ y ∂μ, MomentsOn e D F b a p (Graph.sheet e i T y) u z n ∧
      FiniteString F (Graph.sheet e i T y) u z n := by
  refine Eventually.and ?_ (h.string T u z n)
  exact ae_all_iff.mpr fun l => ae_all_iff.mpr fun t => b₀ l t u z

theorem Readings.read (b₀ : Readings μ e i D F T n b a p) (h : AreaMap H μ F univ)
    (q : ∀ x y, Level a p x y → f x = f y) :
    PolynomialWeight μ e i D F T n (fun x => b x * f x) := by
  intro u z
  filter_upwards [b₀.string h u z] with y d using d.1.reading d.2 q

end QINilpotent.PaperII.Short

module

public import QINilpotent.PaperII.HighestGraph.Input

/-! Vanishing of the indicated column suffices for all of the marked relations. The component along the highest line drops out at the first bracket. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
    {J : Type*} [LieRing J] [LieAlgebra ℝ J] {P : PeriodicModel.Pair ℝ J}
    {b₀ : J}
namespace Frame
variable (f : Frame P U r) (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x) (g : μ (coroot α) = r)

theorem column_iter (u : U) (s : ℝ) (x : V) (n : ℕ) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    Serre.iter (i x) (n+1) (i (d.lower u x + s • x)) = d.column x (n+1) u := by
  intro chart algebra
  induction n with
  | zero =>
    rw [Serre.iter_step,Serre.iter_zero,map_add,map_smul,lie_add,lie_smul,lie_self,smul_zero,
      add_zero]
    rfl
  | succ n ih =>
    rw [Serre.iter_step,ih]
    rfl

theorem kills (z : d.column x (n+1) = 0) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.Kills (f.input d h g) ⟨f.p,f.highest⟩ (n+1) := by
  intro chart algebra a k
  obtain ⟨u,s,m⟩ := f.on_top d h g k
  rw [f.input_top,f.input_eq d h g _ _ m,column_iter,z,LinearMap.zero_apply]

theorem strata (n : ℕ) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.words (f.input d h g).range n = stratum e i n := by
  intro chart algebra
  rw [f.input_range]
  exact words_stratum H n

end Frame

end QINilpotent.PaperII.RankOne

module

public import QINilpotent.PaperII.WallSpectrum.Formula

/-! Extracting the wall words in any specified interval of logarithmic weights. -/
@[expose] public section
namespace QINilpotent.PaperII.WallVolume
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}

def amount (θ : ℝ) (n k : ℕ) := ((n+1:ℕ):ℝ) * θ - (k:ℝ)

def selected (e : ExpChart G L) (i : V →ₗ[ℝ] L) (μ α : T →ₗ[ℝ] ℝ)
    (θ : ℝ) (U : Set ℝ) :=
  {u : L | ∃ n k, WallWord e i μ α n k u ∧ amount θ n k ∈ U}

theorem filtered (d : Setting H Y μ α θ) (U : Set ℝ) :
    wall e i μ α ⊓ Cut.band (step H μ α θ) U =
      Submodule.span ℝ (selected e i μ α θ U) := by
  let A := step H μ α θ
  let R := Submodule.span ℝ (selected e i μ α θ U)
  have incl : R ≤ wall e i μ α ⊓ Cut.band A U := by
    apply Submodule.span_le.mpr
    rintro u ⟨n,k,h,hU⟩
    exact ⟨h.inside,Cut.in_band hU (d.word h)⟩
  have split : wall e i μ α ≤ R ⊔ Cut.band A Uᶜ := by
    refine word_span.le.trans (Submodule.span_le.mpr ?_)
    rintro u ⟨n,k,h⟩
    by_cases q : amount θ n k ∈ U
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨n,k,h,q⟩)
    · exact Submodule.mem_sup_right (Cut.in_band (mem_compl q) (d.word h))
  refine le_antisymm ?_ incl
  rintro x ⟨hx,hb⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (split hx)
  have f : z ∈ Cut.band A U := ((Cut.band A U).add_mem_iff_right (incl hy).2).mp hb
  rwa [Submodule.disjoint_def.mp (Cut.band_disjoint A disjoint_compl_right) z f hz,add_zero]

theorem positive_span (d : Setting H Y μ α θ) :
    positivePart H μ α θ = Submodule.span ℝ (selected e i μ α θ (Ioi 0)) :=
  filtered d _

theorem neutral_span (d : Setting H Y μ α θ) :
    zeroPart H μ α θ = Submodule.span ℝ (selected e i μ α θ {0}) := by
  have b : Cut.band (step H μ α θ) {0} = Cut.eig (step H μ α θ) 0 :=
    le_antisymm (Cut.band_le (by rintro _ rfl; exact le_rfl)) (Cut.in_band rfl)
  rw [← filtered d,b]

end QINilpotent.PaperII.WallVolume

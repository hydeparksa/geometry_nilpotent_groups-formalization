module

public import QINilpotent.PaperII.FaceCut.Raise

/-! The positive volume is fixed by each simple raising. Its determinant equals its square by conjugation along the dual torus direction. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {p : Ramp ι} {F₀ : Finset (Option ι → ℤ)}

theorem squared (h : X ∈ rootSpace M T α) (s : α Z = Real.log 2) (t : ℝ) :
    flow Z.val 1 * flow X t = flow X t * flow X t * flow Z.val 1 := by
  have g := exp_turn Z.val (t • X) 1
  rw [turn_root ((rootSpace M T α).smul_mem t h),one_mul,s,Real.exp_log two_pos,smul_smul,
    two_mul] at g
  rw [← flow_add]
  exact g

namespace Selection
variable {s₀ : Spectrum d m} (v₀ : Selection s₀ p F₀)
include v₀

theorem raising (o : ι) (t : ℝ) :
    Scales (d.plus p) (extend H (flow ((d.lower o)†) t)) 1 := by
  let Z := Real.log 2 • d.dual o
  have g : d.root o Z = Real.log 2 := by simp [Z,d.dual_value]
  have r := (d.raising o).1
  have k := d.closed.line r t
  refine Scales.doubling (v₀.torus Z) (Real.exp_pos _).ne' ?_ ?_ ?_
  · intro u h
    obtain ⟨z,rfl⟩ := m.map.surjective u
    rw [m.intertwine k,m.ρ.line d.closed r]
    exact preserves_flow (s₀.raising_stable p o) t _ h
  · intro u v e
    obtain ⟨z,rfl⟩ := m.map.surjective u
    obtain ⟨w,rfl⟩ := m.map.surjective v
    rw [m.intertwine k,m.intertwine k] at e
    exact congrArg m.map (m.ρ.injective k (m.map.injective e))
  have b := d.closed.line (d.torus.le Z.property) 1
  rw [← extend_mul H b k,← extend_mul H k k,← extend_mul H (operators_mul k k) b,
    squared (d.raising o) g t]

end Selection

end QINilpotent.PaperII.Higher

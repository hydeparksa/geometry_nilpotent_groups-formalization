module

public import QINilpotent.PaperII.RankChains.Primitive
public import QINilpotent.PaperII.RankChains.Sector

/-! Taking the indicated degree, weight and invariants commutes with taking boundaries. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut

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
    {C : Chain L n}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)

noncomputable def edge (H : Stratified e D i c) (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (n k : ℕ) :
    Alt U (Chain L (n+1)) k →ₗ[ℝ] Alt U (Chain L n) k :=
  LinearMap.compAlternatingMapₗ ℝ (boundaryMap H n)

noncomputable def closedMaps (j : ℕ) (t : ℝ) (n k : ℕ) :=
  d.cells j t (n+1) k ⊓ LinearMap.ker (edge H U n k)

noncomputable def exactMaps (j : ℕ) (t : ℝ) (n k : ℕ) :=
  (d.cells j t (n+1) k).map (edge H U n k)

theorem boundary (h : g ∈ d.cells j t (n+1) k) : edge H U n k g ∈ d.cells j t n k := by
  constructor
  · intro r
    exact ⟨graded_iff.mpr (boundary_weight H (graded_iff.mp (h.1 r).1)),
      boundary_level H d.axis_bracket (h.1 r).2⟩
  intro X hx r
  have b := (mem_K.mp (mem_Mstar.mp hx).1.orthogonal).1
  obtain ⟨a,m,rfl⟩ := b
  exact (natural (extend_realises H m) (g r)).symm.trans
    (congrArg (boundaryMap H n) (h.2 _ hx r))

theorem exact_iff :
    f ∈ d.exactMaps j t n k ↔ f ∈ d.cells j t n k ∧
      ∀ r, f r ∈ LinearMap.range (boundaryMap H n) := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨d.boundary hg,fun r => ⟨g r,rfl⟩⟩
  rintro ⟨hf,r⟩
  obtain ⟨p⟩ := primitive d.polar n
  refine ⟨p.lift.compAlternatingMap f,⟨?_,?_⟩,AlternatingMap.ext fun u => p.right _ (r u)⟩
  · intro u
    constructor
    · intro a ha
      have b := p.equiv _ (scalar_blocks H a ha) _ (r u)
      rw [extend_dilation H ha,(hf.1 u).1 a ha,map_smul] at b
      exact b.symm
    apply eigen.mpr
    have b := p.equiv _ d.axis_mem _ (r u)
    have e := eigen.mp (hf.1 u).2
    unfold axis at e
    rw [e,map_smul] at b
    exact b.symm
  intro X hx u
  have b := (mem_K.mp (mem_Mstar.mp hx).1.orthogonal).1
  exact (p.equiv X b _ (r u)).symm.trans (congrArg p.lift (hf.2 _ hx u))

end Data

end QINilpotent.PaperII.RankOne

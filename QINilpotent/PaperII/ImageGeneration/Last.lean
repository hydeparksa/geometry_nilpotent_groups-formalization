module

public import QINilpotent.PaperII.ImageGeneration.Acts

/-! A nonzero homomorphic image of the stratified algebra has a last nonzero layer commuting with its generators. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}
variable {W : Type*} [LieRing W] [LieAlgebra ℝ W] {f : V →ₗ[ℝ] W}

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

theorem last_layer (H : Stratified e D i c) (F : L →ₗ[ℝ] W)
    (bracket : ∀ a b, F (e.ad a b) = ⁅F a,F b⁆)
    (n : ℕ) {u : L} (a : u ∈ stratum e i n) (nonzero : F u ≠ 0) :
    ∃ j ≥ n, ∃ t ∈ stratum e i j, F t ≠ 0 ∧ ∀ v, ⁅F (i v),F t⁆ = 0 := by
  classical
  let P (k : ℕ) := ∃ x ∈ stratum e i k, F x ≠ 0
  have bound (k : ℕ) (hk : P k) : k ≤ c := by
    obtain ⟨x,hx,nx⟩ := hk
    by_contra! h
    rw [H.higher_zero h.le,Submodule.mem_bot] at hx
    exact nx (by rw [hx,map_zero])
  have pk : P n := ⟨u,a,nonzero⟩
  let j := Nat.findGreatest P c
  obtain ⟨t,ht,ne⟩ := show P j from Nat.findGreatest_spec (bound _ pk) pk
  refine ⟨j,Nat.le_findGreatest (bound _ pk) pk,t,ht,ne,fun v => ?_⟩
  rw [← bracket]
  by_contra bad
  have p : P (j+1) := ⟨_,mem_next_stratum v ht,bad⟩
  exact (Nat.not_succ_le_self j) (Nat.le_findGreatest (bound _ p) p)

theorem central_element (H : Stratified e D i c) (g : Extends H f) {v : V} (ne : f v ≠ 0) :
    ∃ w : W, w ≠ 0 ∧ ∀ u, ⁅f u,w⁆ = 0 := by
  obtain ⟨F,h,b⟩ := g
  have eq (x) : F (i x) = f x := LinearMap.congr_fun h x
  obtain ⟨_,_,u,_,n,t⟩ := last_layer H F b 0 (mem_first_stratum e i v) (by rwa [eq])
  exact ⟨_,n,fun x => by rw [← eq]; exact t x⟩

end QINilpotent.PaperII.Images

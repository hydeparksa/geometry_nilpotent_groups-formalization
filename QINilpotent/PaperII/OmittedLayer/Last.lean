module

public import QINilpotent.PaperII.LightFrame.Comparison

/-! The cut is the last non-zero stratum, independently of the upper step bound in the definition of a Carnot chart. -/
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
    {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a₀ : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b₁ : OrthonormalBasis I ℝ U}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E] {P : PeriodicModel.Pair ℝ E}
    {a b d₀ : E} {w₀ w₁ w₂ : L} {φ : P.P →ₗ[ℝ] L}

structure Last (H : Stratified e D i c) (m : ℕ) : Prop where
  third : 2 ≤ m
  live : ∀ {j}, j ≤ m → stratum e i j ≠ ⊥
  zero : ∀ {j}, m < j → stratum e i j = ⊥

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem last_exists (nz : ∃ x y z, H.tensor.T x y z ≠ 0) : ∃ m, Last H m := by
  obtain ⟨x,y,z,r⟩ := nz
  have above {j k : ℕ} (a : stratum e i j = ⊥) (p : j ≤ k) : stratum e i k = ⊥ := by
    induction p with
    | refl => exact a
    | step _ ih => simp [stratum,ih]
  have third : stratum e i 2 ≠ ⊥ := by
    intro w
    have l := mem_next_stratum x (mem_next_stratum y (mem_first_stratum e i z))
    rw [w,Submodule.mem_bot] at l
    exact r l
  let S := (Finset.range c).filter fun j => stratum e i j ≠ ⊥
  have p : 2 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_not_ge (fun h => third (H.higher_zero h))),third⟩
  let h : S.Nonempty := ⟨2,p⟩
  obtain ⟨_,u⟩ := Finset.mem_filter.mp (S.max'_mem h)
  refine ⟨S.max' h,Finset.le_max' _ 2 p,fun {j} g w => u (above w g),?_⟩
  intro j b
  by_contra v
  have a : j ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_not_ge (fun h => v (H.higher_zero h))),v⟩
  exact b.not_ge (Finset.le_max' _ j a)

end QINilpotent.PaperII.RankOne

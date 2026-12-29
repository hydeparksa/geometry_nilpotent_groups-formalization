module

public import QINilpotent.PaperII.OmittedLayer.Read

/-! The bracket in the first omitted layer. Only pairs of complementary degrees contribute. -/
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
namespace Tower
variable (R : Tower H P m)
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L]

noncomputable def omitted : L →ₗ[ℝ] L →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ
    (fun u v => ∑ j ∈ Finset.range (m+1), ⁅R.read j u,R.read (m-j) v⁆)
    (fun x y z => by simp only [map_add,add_lie,Finset.sum_add_distrib])
    (fun t x y => by simp only [map_smul,smul_lie,Finset.smul_sum])
    (fun x y z => by simp only [map_add,lie_add,Finset.sum_add_distrib])
    (fun t x y => by simp only [map_smul,lie_smul,Finset.smul_sum])

theorem omitted_apply (u v : L) :
    R.omitted u v = ∑ j ∈ Finset.range (m+1), ⁅R.read j u,R.read (m-j) v⁆ := rfl

theorem on_layers (h : u ∈ stratum e i j) (g : v ∈ stratum e i k) :
    R.omitted u v = if j+k = m then ⁅R.read j u,R.read k v⁆ else 0 := by
  rw [R.omitted_apply]
  by_cases p : j ≤ m
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · split
      · rw [show m-j = k by omega]
      rw [R.read_zero (show k ≠ m-j by omega) g,lie_zero]
    intro l _ b
    rw [R.read_zero (Ne.symm b) h,zero_lie]
  rw [ite_eq_right (by omega)]
  apply Finset.sum_eq_zero
  intro l t
  rw [Finset.mem_range] at t
  rw [R.read_zero (show j ≠ l by omega) h,zero_lie]

theorem value (p : j+k = m) (g : (a,u) ∈ R.joint j) (h : (b,v) ∈ R.joint k) :
    R.omitted u v = ⁅a,b⁆ := by
  rw [R.on_layers (R.second g) (R.second h),ite_eq_left p,R.read_eq (by omega) g,
    R.read_eq (by omega) h]

theorem off (p : j+k ≠ m) (g : u ∈ stratum e i j) (h : v ∈ stratum e i k) :
    R.omitted u v = 0 := by rw [R.on_layers g h,ite_eq_right p]

theorem part (u v : L) : R.omitted u v ∈ P.part ((m:ℤ)+2) := by
  rw [R.omitted_apply]
  apply Submodule.sum_mem
  intro j b
  rw [Finset.mem_range] at b
  have t := P.part_lie (R.read_mem j u) (R.read_mem (m-j) v)
  rwa [show (j:ℤ)+1+((↑(m-j):ℤ)+1) = m+2 by omega] at t

end Tower

end QINilpotent.PaperII.RankOne

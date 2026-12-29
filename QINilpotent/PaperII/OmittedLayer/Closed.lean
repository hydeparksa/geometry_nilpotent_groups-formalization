module

public import QINilpotent.PaperII.OmittedLayer.Omission

/-! Skew symmetry and the cocycle identity for the omitted bracket follow before pairing with any functional. -/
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

theorem skew (u v : L) : R.omitted u v = -R.omitted v u := by
  induction u using H.layer_induction with
  | zero => simp
  | add x y a b => rw [map_add,LinearMap.add_apply,map_add,a,b,neg_add]
  | mem j u h =>
    induction v using H.layer_induction with
    | zero => simp
    | add x y a b => rw [map_add,map_add,LinearMap.add_apply,a,b,neg_add]
    | mem k v g =>
      rw [R.on_layers h g,R.on_layers g h,add_comm k]
      split
      · exact (lie_skew _ _).symm
      rw [neg_zero]

theorem diagonal (u : L) : R.omitted u u = 0 := by
  have t := R.skew u u
  have z : (2:ℝ) • R.omitted u u = 0 := by rw [two_smul,add_eq_zero_iff_eq_neg]; exact t
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

theorem on_three (h : u ∈ stratum e i j) (g : v ∈ stratum e i k)
    (b : w₀ ∈ stratum e i n) : R.omitted u (e.ad v w₀) =
      R.omitted (e.ad u v) w₀ + R.omitted v (e.ad u w₀) := by
  by_cases a : j+k+n+1 = m
  · rw [R.on_layers h (H.ad_mem g b),R.on_layers (H.ad_mem h g) b,
      R.on_layers g (H.ad_mem h b),ite_eq_left (by omega),ite_eq_left (by omega),
      ite_eq_left (by omega),R.read_lie (by omega) g b,R.read_lie (by omega) h g,
      R.read_lie (by omega) h b,leibniz_lie]
  rw [R.off (by omega) h (H.ad_mem g b),R.off (by omega) (H.ad_mem h g) b,
    R.off (by omega) g (H.ad_mem h b),add_zero]

theorem rule (u v w : L) : R.omitted u (e.ad v w) =
    R.omitted (e.ad u v) w + R.omitted v (e.ad u w) := by
  induction u using H.layer_induction with
  | zero => simp
  | add x y a b =>
    simp only [map_add,LinearMap.add_apply,add_apply,a,b]
    abel
  | mem j u h =>
    induction v using H.layer_induction with
    | zero => simp
    | add x y a b =>
      simp only [map_add,LinearMap.add_apply,add_apply,a,b]
      abel
    | mem k v g =>
      induction w using H.layer_induction with
      | zero => simp
      | add x y a b =>
        simp only [map_add,a,b]
        abel
      | mem n w b => exact R.on_three h g b

theorem closed (u v w : L) : R.omitted (e.ad u v) w =
    R.omitted (e.ad u w) v - R.omitted (e.ad v w) u := by
  have h := R.rule u v w
  rw [R.skew u,R.skew v] at h
  rw [← sub_eq_iff_eq_add.mpr h]
  abel

end Tower

end QINilpotent.PaperII.RankOne

module

public import QINilpotent.PaperII.Binary.Transform

/-! The second-layer matrix and its elementary differentials. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume
open scoped Submodule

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
    {σ : Action V W} {q : ℕ} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)


noncomputable def entry (x : V) (a₁ : U) (j k : ℕ) :=
  e.ad (i (d.rung x a₁ j)) (i (d.rung x a₁ k))

theorem entry_skew (j k : ℕ) : d.entry x a₁ j k = -d.entry x a₁ k j :=
  ExpChart.ad_skew H.smooth _ _

theorem entry_lower (z : d.entry x a₁ j k = 0) :
    d.entry x a₁ (j+1) k + d.entry x a₁ j (k+1) = 0 := by
  unfold entry at *
  rw [rung_succ,rung_succ]
  exact d.differentiate (d.member a₁).1 z

include h in
theorem entry_raise (a : ‖a₁‖ = 1) (z : d.entry x a₁ (j+1) (k+1) = 0) :
    ((j+1:ℝ)*(μ (coroot α) - j)) • d.entry x a₁ j (k+1) +
    ((k+1:ℝ)*(μ (coroot α) - k)) • d.entry x a₁ (j+1) k = 0 := by
  unfold entry at *
  have s := d.differentiate (d.upper a₁).1 z
  rwa [d.rung_raise h a,d.rung_raise h a,map_smul i,map_smul i,map_smul e.ad,
    smul_apply,map_smul] at s

include h in
theorem entry_zero_row (a : ‖a₁‖ = 1) (r : (k : ℝ) < μ (coroot α))
    (z : d.entry x a₁ 0 (k+1) = 0) : d.entry x a₁ 0 k = 0 := by
  unfold entry at *
  rw [rung_zero] at *
  have s := d.differentiate (d.upper a₁).1 z
  rw [d.kills h,d.rung_raise h a,map_zero,map_zero,zero_apply,zero_add,
    map_smul i,map_smul] at s
  exact (smul_eq_zero.mp s).resolve_left (by have := sub_pos.mpr r; positivity)

include h in
theorem entry_change (p : finrank ℝ U = 1) (a : ‖a₁‖ = 1)
    (b : Based (fullGroup H.horizontal) Y μ α X) (s : Even (j+k)) :
    extend H X (d.entry x a₁ j k) = d.entry x a₁ j k := by
  obtain ⟨r,z,t⟩ := d.direction_sign p a b.chamber
  have g : r^(j+k) = 1 := by
    obtain ⟨m,v⟩ := s
    rw [v,← two_mul,pow_mul,z,one_pow]
  have l := extend_lift H (subset_closure b.full)
  unfold entry
  change (extend H X).toLinearMap _ = _
  rw [l.generator,l.first,d.rung_change h b,d.rung_change h b,t,rung_smul,rung_smul,
    map_smul i,map_smul i,map_smul e.ad,smul_apply,map_smul,smul_smul,← pow_add,g,one_smul]

end Data

end QINilpotent.PaperII.RankOne

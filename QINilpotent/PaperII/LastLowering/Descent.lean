module

public import QINilpotent.PaperII.LastLowering.Norm

/-! Whenever the first cut is positive, a unit short lowering is non-zero. Each term of its derivative gains exactly one unit of loss. -/
@[expose] public section
namespace QINilpotent.PaperII.LastLowering
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass LastCut
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {b : Volume H μ α 2}
    {U R₀ : V →L[ℝ] V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {z z' : W}

namespace Model
variable (m : Model H W)

theorem lower_ne (d : ActivePair (fullGroup H.horizontal) Y μ α)
    (a : UnitLowering (fullGroup H.horizontal) α X) (w : WallWord e i μ α n k u)
    (p : 0 < amount 2 n k) (v : u ≠ 0) : m.infinitesimal X u ≠ 0 := by
  let r := ((n+1:ℕ):ℝ) * μ (coroot α) - 2*k
  have pos : 0 < r := by
    have e := mul_le_mul_of_nonneg_left d.four (Nat.cast_nonneg (α := ℝ) (n+1))
    unfold amount at p
    unfold r
    linarith
  let z := m.map.symm u
  have h : m.ρ.d (coroot α).val z = r • z := by
    apply m.map.injective
    rw [map_smul,show m.map z = u from m.map.apply_symm_apply _]
    exact m.eigen d w
  have t := lowering_norm m.ρ d.toChamber d.ne a h
  have ne : z ≠ 0 := (map_ne_zero_iff m.map.symm m.map.symm.injective).mpr v
  have g : 0 < ‖z‖ := norm_pos_iff.mpr ne
  have b : 0 < ‖m.ρ.d X z‖^2 := t.symm ▸ (by positivity)
  change m.map (m.ρ.d X z) ≠ 0
  exact (map_ne_zero_iff m.map m.map.injective).mpr fun e => by simp [e] at b

theorem shift (a : X ∈ rootSpace M T (-α))
    (h : x ∈ hSpace T (μ - (k:ℝ) • α)) :
    X x ∈ hSpace T (μ - ((k+1:ℕ):ℝ) • α) := by
  rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,← sub_sub,sub_eq_add_neg (μ - _)]
  exact root_shift a h

theorem lower_mem (a : X ∈ rootSpace (fullGroup H.horizontal) T (-α))
    (w : WallWord e i μ α n k u) :
    m.infinitesimal X u ∈ Submodule.span ℝ {y | WallWord e i μ α n (k+1) y} := by
  induction w with
  | first hx => rw [m.first a.1]; exact Submodule.subset_span (WallWord.first (shift a hx))
  | @more l n k x u hx hw ih =>
    rw [m.bracket a.1]
    apply Submodule.add_mem
    · apply Submodule.subset_span
      rw [show l + k + 1 = l + 1 + k by omega]
      exact WallWord.more (shift a hx) hw
    · have incl : Submodule.span ℝ {y | WallWord e i μ α n (k+1) y} ≤
          (Submodule.span ℝ {y | WallWord e i μ α (n+1) (l+k+1) y}).comap
            (e.ad (i x)).toLinearMap := by
        apply Submodule.span_le.mpr
        intro y hy
        rw [add_assoc]
        exact Submodule.subset_span (WallWord.more hx hy)
      exact incl ih

end Model

end QINilpotent.PaperII.LastLowering

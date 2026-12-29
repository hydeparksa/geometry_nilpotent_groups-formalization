module

public import QINilpotent.PaperII.ShortOdd.Data

/-! The Euler test at the penultimate rung kills one corner of the bracket table. Raising and reflection then clear both outside rows, apart from the two opposite corners. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B : L →L[ℝ] L} {n j k : ℕ} {u v : L} {θ t : ℝ}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {a₁ : U} {q : ℕ}

namespace OddString
variable
    (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)
    (s : nodes (fullGroup H.horizontal) Y = {α})
    (p : finrank ℝ U = 1) (a : ‖a₁‖ = 1)
    (w : μ (coroot α) = q) (odd : Odd q)
    (bad : ¬ positiveTest H (fullGroup H.horizontal))
include d h s p a w odd bad

theorem left (j : ℕ) (g : j < q) : d.entry x a₁ 0 j = 0 := by
  replace g : j ≤ q-1 := by omega
  induction g using Nat.decreasingInduction with
  | self =>
    by_contra n
    obtain ⟨_,r⟩ := d.axis_realised
    have y := ad_eig r (d.axis_first (d.rung_axis h a₁ 0))
      (d.axis_first (d.rung_axis h a₁ (q-1)))
    apply bad
    refine fixed_test h s (j := 1) (by decide)
      (mem_next_stratum _ (mem_first_stratum _ _ _)) n (mem_eig.mp y) ?_
      (fun _ b => d.entry_change h p a b ?_)
    · have l : ((q-1 : ℕ):ℝ) < q := by exact_mod_cast Nat.sub_lt odd.pos one_pos
      push_cast
      linarith
    · rw [Nat.even_iff]
      have := Nat.odd_iff.mp odd
      omega
  | of_succ j t ih =>
    exact d.entry_zero_row h a (by rw [w]; exact_mod_cast (show j < q by omega)) ih

theorem right (j : ℕ) (g : j ≤ q) (b : 0 < j) : d.entry x a₁ q j = 0 := by
  have r := left d h s p a w odd bad (q-j) (by omega)
  obtain ⟨u,m⟩ := d.rung_reflect h p a w (show q ≤ q from le_rfl)
  obtain ⟨v,l⟩ := d.rung_reflect h p a w g
  let A := weyl (d.lower a₁)
  have o : A ∈ operators (K (fullGroup H.horizontal)) :=
    principal_sub _ ((d.normal_direction a).weyl_mem d.toChamber)
  have z : e.ad (i (A (d.rung x a₁ q))) (i (A (d.rung x a₁ j))) = 0 := by
    unfold Data.entry at r
    unfold A
    rw [m,l,Nat.sub_self,map_smul i,map_smul i,
      map_smul e.ad,smul_apply,map_smul,r,smul_zero,smul_zero]
  have z' := Graph.commute_image (H := H) (mem_K.mp (adj_K o)).1 z
  rwa [← mul_apply_eq_comp,← mul_apply_eq_comp,(mem_K.mp o).2,
    one_apply_eq_self, one_apply_eq_self] at z'

end OddString

end QINilpotent.PaperII.Short

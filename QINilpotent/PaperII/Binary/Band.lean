module

public import QINilpotent.PaperII.Binary.Entries

/-! An even cut below the middle annihilates both outer triangles of the bracket matrix. -/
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
    {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : ℕ} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)
variable [FiniteDimensional ℝ U] (p : finrank ℝ U = 1) (a : ‖a₁‖ = 1)
    (w : μ (coroot α) = q) (bad : ¬ positiveTest H (fullGroup H.horizontal))
include d h p a w bad

theorem entry_even (s : Even (j+k)) (t : j+k < q) :
    d.entry x a₁ j k = 0 := by
  by_contra n
  obtain ⟨_,r⟩ := d.axis_realised
  have g := ad_eig r (d.axis_first (d.rung_axis h a₁ j)) (d.axis_first (d.rung_axis h a₁ k))
  apply bad
  refine d.fixed_test h (j := 1) (by decide)
    (mem_next_stratum _ (mem_first_stratum _ _ _)) n (mem_eig.mp g) ?_
    (fun _ b => d.entry_change h p a b s)
  have f : (j:ℝ) + k < q := by exact_mod_cast t
  linarith

theorem entry_small (s : Even n) (t : n < q) (b : j+k ≤ n) : d.entry x a₁ j k = 0 := by
  induction j generalizing k with
  | zero =>
    by_cases v : Even k
    · exact d.entry_even h p a w bad (by simpa) (by omega)
    rw [Nat.even_iff] at s v
    exact d.entry_zero_row h a (by rw [w]; exact_mod_cast (show k < q by omega))
      (d.entry_even h p a w bad (by rw [Nat.even_iff]; omega) (by omega))
  | succ j ih =>
    have g := d.entry_lower (ih (k := k) (by omega))
    rwa [ih (k := k+1) (by omega), add_zero] at g

theorem entry_large (s : Even n) (t : n < q) (f : j ≤ q) (g : k ≤ q)
    (b : (q-j)+(q-k) ≤ n) : d.entry x a₁ j k = 0 := by
  have r := d.entry_small h p a w bad s t b
  obtain ⟨u,m⟩ := d.rung_reflect h p a w f
  obtain ⟨v,l⟩ := d.rung_reflect h p a w g
  let A := weyl (d.lower a₁)
  have o : A ∈ operators (K (fullGroup H.horizontal)) :=
    principal_sub _ ((d.normal_direction a).weyl_mem d.toChamber)
  have z : e.ad (i (A (d.rung x a₁ j))) (i (A (d.rung x a₁ k))) = 0 := by
    unfold entry at r
    unfold A
    rw [m,l,map_smul i,map_smul i,
      map_smul e.ad,smul_apply,map_smul,r,smul_zero,smul_zero]
  have z' := Graph.commute_image (H := H) (mem_K.mp (adj_K o)).1 z
  rwa [← mul_apply_eq_comp,← mul_apply_eq_comp,(mem_K.mp o).2,
    one_apply_eq_self, one_apply_eq_self] at z'

end Data

end QINilpotent.PaperII.RankOne

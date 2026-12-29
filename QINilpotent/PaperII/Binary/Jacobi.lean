module

public import QINilpotent.PaperII.Binary.Interior

/-! All surviving brackets centralise the highest line when the interior is large enough. -/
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
variable (s₀ : Even n) (t₀ : n < q) (n₁ : q ≤ n + 2) (n₂ : q + 1 ≤ 2*n)
include s₀ t₀ n₁ n₂

theorem entry_left (f : j ≤ n) (g : k ≤ q) : e.ad (i x) (d.entry x a₁ j k) = 0 := by
  induction k using Nat.strong_induction_on generalizing j with
  | ind k ih =>
    by_cases b : k ≤ n
    · exact d.entry_jacobi (d.entry_small h p a w bad s₀ t₀ (by omega))
        (d.entry_small h p a w bad s₀ t₀ (by omega))
    by_cases c : q + 1 < j+k
    · rw [d.entry_large h p a w bad s₀ t₀ (by omega) g (by omega),map_zero]
    obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2,by omega⟩
    by_cases z : j + (l+2) ≤ q
    · exact d.entry_shift (d.entry_small h p a w bad s₀ t₀ (by omega))
        (ih (l+1) (by omega) (by omega) (by omega))
        (ih l (by omega) (by omega) (by omega))
    exact d.entry_retract h a (by rw [w]; exact_mod_cast (show j < q by omega))
      (d.entry_large h p a w bad s₀ t₀ (by omega) g (by omega))
      (ih (l+1) (by omega) (by omega) (by omega))

theorem entry_central (f : j ≤ q) (g : k ≤ q) : e.ad (i x) (d.entry x a₁ j k) = 0 := by
  by_cases b : j ≤ n
  · exact d.entry_left h p a w bad s₀ t₀ n₁ n₂ b g
  by_cases c : k ≤ n
  · rw [entry_skew,map_neg,d.entry_left h p a w bad s₀ t₀ n₁ n₂ c f,neg_zero]
  rw [d.entry_large h p a w bad s₀ t₀ f g (by omega),map_zero]

end Data

end QINilpotent.PaperII.RankOne

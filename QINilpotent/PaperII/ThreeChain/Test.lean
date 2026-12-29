module

public import QINilpotent.PaperII.ThreeChain.Obstruction
public import QINilpotent.PaperII.ThreeChain.Weights
public import QINilpotent.PaperII.ThreeChain.Live
public import QINilpotent.PaperII.ThreeChain.Boundary

/-! In the closed case the final pair survives in homology. In the other case the previous pair gives the Euler test. -/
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
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
    {F₁ F₂ F₃ : U →ₗ[ℝ] L} {z₁ z₂ z₃ : L} {ξ η ζ : L →L[ℝ] ℝ}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)

include h in
theorem closed_chain_test (b : OrthonormalBasis I ℝ U)
    (last : d.column x (n+2) ≠ 0) (r : d.column x (n+3) = 0)
    (p : 0 < (2*n+6:ℝ) * μ (coroot α) - 4)
    (z : bracketSum e b (d.column x (n+1)) (d.column x (n+2)) = 0) :
    positiveTest H (fullGroup H.horizontal) := by
  have a : Cycle e (d.chain x b n) := three_closed H (fun _ => rfl)
    (fun u => LinearMap.congr_fun r u) z
  exact d.cycle_test h ⟨n+3,by omega⟩ (d.chain_degree b n) p (d.chain_axis h b n) a
    (d.survives h (d.chain_loss h b n) (d.three_live b h.nonzero last))
    (fun _ g => d.three_based h g b _ _) (d.three_fixed h b n)

include h in
theorem chain_test [FiniteDimensional ℝ U]
    (last : d.column x (n+2) ≠ 0) (r : d.column x (n+3) = 0)
    (p : 2 < ((n:ℝ)+2) * μ (coroot α) ∨ (c = 3 ∧ n = 0 ∧ μ (coroot α) = 1)) :
    positiveTest H (fullGroup H.horizontal) := by
  let b := stdOrthonormalBasis ℝ U
  rcases p with p | ⟨s,rfl,e⟩
  · have t : 0 < μ (coroot α) := pos_of_mul_pos_right (by linarith : 0 < ((n:ℝ)+2) * μ (coroot α))
      (by positivity)
    by_cases z : bracketSum e b (d.column x (n+1)) (d.column x (n+2)) = 0
    · exact d.closed_chain_test h b last r (by linarith) z
    exact d.obstruction_test h b r p z
  have t := d.bracket_degree b x (0+1) (0+2)
  rw [H.higher_zero (by omega),Submodule.mem_bot] at t
  exact d.closed_chain_test h b last r (by norm_num [e]) t

end Data

end QINilpotent.PaperII.RankOne

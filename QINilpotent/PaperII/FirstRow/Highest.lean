module

public import QINilpotent.PaperII.FirstRow.Weight

/-! Choose a highest vector in the obstruction space. It commutes
with every internal raising operator which kills the test point. -/
@[expose] public section
namespace QINilpotent.PaperII.FirstRow
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Loss FaceOrbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W} {u : d.indices}

structure Leading (d : System G T W) (D : T) (j : W) (x : V)
    (γ : T →ₗ[ℝ] ℝ) (Y : V →L[ℝ] V) : Prop where
  mem : Y ∈ obstruction d j x
  root : Y ∈ rootSpace G T (-γ)
  ne : Y ≠ 0
  highest : ∀ α, ∀ Z ∈ obstruction d j x, Z ∈ rootSpace G T α → Z ≠ 0 → α D ≤ (-γ) D

theorem leading (D : T) (m : x ∈ hSpace T μ) (b : ¬ Good d j x) :
    ∃ γ Y, Leading d D j x γ Y := by
  obtain ⟨α,Y,a,k,n,e⟩ := maximal (M := obstruction d j x) d.torus D
    (fun _ z => in_algebra d j (d.part_le _ z.1)) (obstruction_ne b)
    (fun H _ z => invariant m H z)
  refine ⟨-α,Y,a,by rwa [neg_neg],n,?_⟩
  rw [neg_neg]
  exact e

variable {b : Leading d D j x γ Y}

theorem Leading.outside (b : Leading d D j x γ Y) : d.label γ = j := by
  simpa only [neg_neg] using label b.mem.1.1 b.root b.ne

theorem Leading.acts (b : Leading d D j x γ Y) : Y ∉ annihilating (d.row 0) :=
  fun p => b.ne (d.separate b.mem.1 p)

theorem Leading.killed (b : Leading d D j x γ Y) (p : 0 < d.height j) (v : y ∈ d.row 0) :
    (Y†) y = 0 := by
  apply Chart.kills d.exposed (d.torus.adj_root d.closed d.polar b.root) _ v
  rwa [neg_neg,← d.eval,b.outside]

theorem Leading.commutes (b : Leading d D j x γ Y) (a : X ∈ rootSpace G T (-α))
    (p : 0 < α D) (q : d.label α = 0) (e : (X†) x = 0) : br (X†) Y = 0 := by
  have m := d.torus.adj_root d.closed d.polar a
  rw [neg_neg] at m
  have v := internal m q
  have w : Internal d ((X†)†) := by
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact internal a (by rw [map_neg,q,neg_zero])
  by_contra n
  have t := b.highest _ _ (v.stable w (e.trans (zero_smul ℝ x).symm) b.mem)
    (root_bracket d.closed m b.root) n
  rw [LinearMap.add_apply] at t
  exact (lt_add_of_pos_left _ p).not_ge t

end QINilpotent.PaperII.FirstRow

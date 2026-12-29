module

public import QINilpotent.PaperII.Edge.Angle

/-! The bracket string at two neighbouring nodes ends in
the reflection of the starting root. Only non-vanishing is needed. -/
@[expose] public section
namespace QINilpotent.PaperII.Edge
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}

noncomputable def multiplicity (G : Subgroup (V ≃ₗ[ℝ] V)) (α : T →ₗ[ℝ] ℝ) :=
  finrank ℝ (rootSpace G T (-α))

theorem powers (c : Chamber G D) (x : X ∈ rootSpace G T (-α))
    (y : Y ∈ rootSpace G T (-δ)) (n : ℕ) :
    (br X ^ n) Y ∈ rootSpace G T (-δ - (n : ℝ) • α) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [step,Nat.cast_succ,add_smul,one_smul,show -δ - ((n : ℝ) • α + α) =
      -α + (-δ - (n : ℝ) • α) by abel]
    exact root_bracket c.closed x ih

theorem on_mirror (c : Chamber G D) (x : X ∈ rootSpace G T (-α))
    (y : Y ∈ rootSpace G T (-δ)) (w : -δ (coroot α) = n) :
    (br X ^ n) Y ∈ rootSpace G T (mirror α (-δ)) := by
  rw [mirror,LinearMap.neg_apply,w]
  exact powers c x y n

theorem survives (c : Chamber G D) (h : α ≠ 0) (x : X ∈ rootSpace G T (-α)) (nx : X ≠ 0)
    (y : Y ∈ rootSpace G T (-δ)) (ny : Y ≠ 0) (z : br (X†) Y = 0)
    (w : -δ (coroot α) = n) : (br X ^ n) Y ≠ 0 := by
  let r := (Real.sqrt (dot α X X))⁻¹
  have u : UnitLowering G α (r • X) := Strings.normalise h x nx
  have p := y.2 (coroot α)
  rw [LinearMap.neg_apply,w] at p
  have k : br ((r • X)†) Y = 0 := by rw [adj_smul,map_smul br,LinearMap.smul_apply,z,smul_zero]
  obtain ⟨j,e,m,_⟩ := (u.commutator c h).top p k ny
  have eq : n = j := by exact_mod_cast e
  intro t
  rw [← eq,map_smul br,smul_pow,LinearMap.smul_apply,t,smul_zero] at m
  exact m rfl

end QINilpotent.PaperII.Edge

module

public import QINilpotent.PaperII.Envelope.Fixed

/-! Paper II §11, mult:proper. The two ends of a wall with a
one-dimensional highest weight space. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

structure Data (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ α : T →ₗ[ℝ] ℝ) : Prop
    extends Generated G D μ where
  line : finrank ℝ (hSpace T μ) = 1
  node : α ∈ nodes G D
  marked : α ∈ active G D μ
  reduced : Strings.Reduced G α

namespace Data
variable (d : Data G D μ α)
include d

theorem single : ({α} : Set _) ⊆ nodes G D := singleton_subset_iff.mpr d.node

theorem ne : α ≠ 0 := ne_of_positive d.node.1

theorem pos : 0 < μ (coroot α) := (d.active_iff d.node.1).mp d.marked

theorem bottom : mirror α μ ∈ weights μ {α} :=
  d.internal d.single d.node.1 (AddSubmonoid.subset_closure (mem_singleton α)) (d.first _)

theorem bottom_line : finrank ℝ (hSpace T (mirror α μ)) = 1 :=
  (mirror_size d.toChamber d.node.1 μ).trans d.line

theorem lower_bound (b : ν ∈ weights μ {α}) : -μ (coroot α) ≤ ν (coroot α) := by
  obtain ⟨X,u⟩ := unit_exists d.node.1
  exact (d.wall d.node u b).1

theorem index (b : ν ∈ weights μ {α}) :
    ∃ n : ℕ, (n : ℝ) ≤ μ (coroot α) ∧ ν = μ - (n : ℝ) • α := by
  obtain ⟨n,h⟩ := AddSubmonoid.mem_closure_singleton.mp b.2
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  have eq : ν = μ - (n : ℝ) • α := by rw [h,sub_sub_cancel]
  have z := d.lower_bound b
  rw [eq,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,coroot_value d.ne] at z
  exact ⟨n,by linarith,eq⟩

theorem raise (l : X ∈ rootSpace G T (-α)) : X† ∈ rootSpace G T α := by
  simpa only [neg_neg] using d.torus.adj_root d.closed d.polar l

theorem up (l : X ∈ rootSpace G T (-α)) : X† ∈ preserving (piece μ {α}) := by
  obtain ⟨H,h⟩ := outside d.toChamber d.single
  exact (Chart.nonnegative d.torus (d.exposes h) (d.raise l)
    (h.vanish α (mem_singleton α)).ge).2

end Data

end QINilpotent.PaperII.WallLine

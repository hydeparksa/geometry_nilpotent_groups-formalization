module

public import QINilpotent.PaperII.Absolute.Complex

/-! Nilpotence of simultaneous raisings follows from the positive multigrading. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
open Serre
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

noncomputable def up (s₀ : Spectrum d m) (o : ι) := (s₀.down o)†

theorem finite_fibre {a : Option ι → ℤ} {z : W} (k : 0 < a none) (h : z ∈ s₀.fibre a) : FiniteHeight s₀.up z := by
  by_cases n : z = 0
  · rw [n]; exact .zero
  have t := height_pos (s₀.occurs (s₀.active_iff.mp
    ((Submodule.ne_bot_iff _).mpr ⟨z,h,n⟩)))
  apply FiniteHeight.step
  intro o
  exact finite_fibre (a := a - unit (some o)) (by simpa [unit] using k) (s₀.shift_up k h o)
termination_by (height a).toNat
decreasing_by
  have f := height_add (a - unit (some o)) (unit (some o))
  rw [sub_add_cancel,height_unit] at f
  omega

theorem finite (k : z ∈ s₀.level n) : FiniteHeight s₀.up z := by
  have l : s₀.level n ≤ FiniteHeight.subspace s₀.up := by
    refine s₀.level_le ?_
    intro a t _ x u
    exact s₀.finite_fibre (by omega) u
  exact l k

theorem preserved (n : ℕ) (o : ι) : s₀.down o ∈ preserving (s₀.level n) :=
  fun _ h => s₀.stable (d.lowering o).1.1 (d.lower_face o) h

theorem preserved_up (n : ℕ) (o : ι) : (s₀.down o)† ∈ preserving (s₀.level n) := by
  rw [down,← m.ρ.d_adj]
  exact fun _ h => s₀.stable (d.raising o).1 (d.raise_face o) h

end Spectrum

end QINilpotent.PaperII.Higher

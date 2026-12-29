module

public import QINilpotent.PaperII.ActualWeights.Operators

/-! The shifts of weights within a stratum are actual shifts of multidegrees. -/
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
    {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

noncomputable def down (_s : Spectrum d m) (o : ι) := m.ρ.d (d.lower o)

theorem shift_down (p : 0 < a none) (h : z ∈ s₀.fibre a) (o : ι) :
    s₀.down o z ∈ s₀.fibre (a + Serre.unit (some o)) := by
  obtain ⟨n,k⟩ : ∃ n : ℕ, a none = (n:ℤ)+1 := ⟨(a none-1).toNat,by omega⟩
  apply s₀.identify (n := n) (by simp [Serre.unit,k])
  · exact s₀.stable (d.lowering o).1.1 (d.lower_face o) (s₀.in_level k h)
  rw [d.move_down]
  exact Rep.shift d.torus d.closed (d.lowering o).1 (s₀.character p h)

theorem shift_up (p : 0 < a none) (h : z ∈ s₀.fibre a) (o : ι) :
    ((s₀.down o)†) z ∈ s₀.fibre (a - Serre.unit (some o)) := by
  obtain ⟨n,k⟩ : ∃ n : ℕ, a none = (n:ℤ)+1 := ⟨(a none-1).toNat,by omega⟩
  rw [down,← m.ρ.d_adj]
  apply s₀.identify (n := n) (by simp [Serre.unit,k])
  · exact s₀.stable (d.raising o).1 (d.raise_face o) (s₀.in_level k h)
  rw [d.move_up]
  exact Rep.shift d.torus d.closed (d.raising o) (s₀.character p h)

theorem mixed (b : o ≠ l) (w : W) :
    ((s₀.down o)†) (s₀.down l w) = s₀.down l (((s₀.down o)†) w) := by
  have t := different_nodes d.toChamber (d.node o) (d.node l) (d.inj.ne b)
    (d.lowering o).1 (d.lowering l).1
  have v := m.ρ.d_br d.closed (d.raising o).1 (d.lowering l).1.1
  rw [t,map_zero,m.ρ.d_adj] at v
  exact sub_eq_zero.mp (DFunLike.congr_fun v.symm w)

end Spectrum

end QINilpotent.PaperII.Higher

module

public import QINilpotent.PaperII.RankString.Split

/-! No boundary from four arguments can have loss two. -/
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

theorem low_chains (A : L →L[ℝ] L) (n : ℕ) :
    part (band A (Iic (-2))) n ≤ levels A n (Iio (1-2*n)) := by
  induction n with
  | zero =>
    exact le_top.trans ((empty_fixed A).trans (in_band (by simp)))
  | succ n ih =>
    apply part_step
    intro x hx C hC
    refine band_induction (motive := fun y =>
      insertAt n y C ∈ levels A (n+1) (Iio (1-2*((n+1:ℕ):ℝ)))) hx ?_ ?_ ?_
    · intro r hr y hy
      exact low_mono (by rw [mem_Iic] at hr; push_cast; linarith) A _ (low_insert hy (ih hC))
    · rw [insert_zero]; exact Submodule.zero_mem _
    intro x y a b
    rw [insert_add]
    exact Submodule.add_mem _ a b

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U) (h : Summit (fullGroup H.horizontal) Y μ x)
include d h

theorem four_low (C : Chain L 4) : C ∈ levels (lossMap H μ α) 4 (Iio (-4)) := by
  let A := lossMap H μ α
  have t : C ∈ part (ℝ ∙ i x ⊔ band A (Iic (-2))) (3+1) := by
    rw [d.loss_split h,part_top]
    exact Submodule.mem_top
  rw [part_line] at t
  obtain ⟨_,⟨B,hB,rfl⟩,C',hC,rfl⟩ := Submodule.mem_sup.mp t
  exact Submodule.add_mem _
    (low_mono (by norm_num) A _ (low_insert (d.no_loss h) (low_chains A 3 hB)))
    (low_mono (by norm_num) A _ (low_chains A 4 hC))

theorem survives {C : Chain L 3} (v : C ∈ level (lossMap H μ α) 3 (-4)) (nz : C ≠ 0) :
    C ∉ LinearMap.range (boundaryMap H 3) := by
  rintro ⟨B,rfl⟩
  obtain ⟨_,m⟩ := d.loss_realised μ
  exact nz (Submodule.disjoint_def.mp (low_disjoint (lossMap H μ α) 3 le_rfl) _
    (boundary_low H (Homology.bracket m) (d.four_low h B)) v)

end Data

end QINilpotent.PaperII.RankOne

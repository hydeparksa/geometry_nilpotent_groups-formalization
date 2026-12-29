module

public import QINilpotent.PaperII.ZeroGram.Profile

/-! Each simple neighbour is a line. Choose a vector of squared norm equal to half its root length squared. -/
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
    {R₁ : Finset (ι → ℤ)} {N₁ : Finset ι}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀
variable (p : Profile d.matrix s₀.present a R₁) (g : Neighbours R₁ N₁)

theorem absent (t : 0 < b none) (n : ¬s₀.present b) (h : z ∈ s₀.fibre b) : z = 0 := by
  by_contra v
  exact n ⟨t,(Submodule.ne_bot_iff _).mpr ⟨_,h,v⟩⟩

omit s₀ in
theorem label_at (u : InternalZero d.matrix a) (o l : ι) :
    Serre.mark d.matrix (some o) (a - Serre.unit (some l)) =
      -d.matrix.entry (some o) (some l) := by
  rw [sub_eq_add_neg,Serre.mark_add,Serre.mark_neg,Serre.mark_unit,u,zero_add]

include p in
theorem pos_near (o : ι) : 0 < (a - Serre.unit (some o) : Option ι → ℤ) none := by
  simpa [Serre.unit] using p.height

include p g

theorem simple_line (k : o ∈ N₁) :
    finrank ℝ (s₀.fibre (a - Serre.unit (some o))) = 1 :=
  s₀.line_of_real ((p.near g o).mpr k) (p.real_near g k)

theorem vector (k : o ∈ N₁) :
    ∃ z ∈ s₀.fibre (a - Serre.unit (some o)), ‖z‖^2 = factor (d.root o) := by
  obtain ⟨v,h,t⟩ := (Submodule.ne_bot_iff _).mp ((p.near g o).mpr k).2
  refine ⟨_,Submodule.smul_mem _ (Real.sqrt (factor (d.root o)) * ‖v‖⁻¹) h,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr t),mul_one,Real.sq_sqrt (factor_pos (d.ne o)).le]

theorem above_zero (h : z ∈ s₀.fibre (a - Serre.unit (some o))) :
    ((s₀.down o)†) z = 0 :=
  s₀.absent (by simpa [Serre.unit] using p.height) (p.no_double g o)
    (s₀.shift_up (s₀.pos_near p o) h o)

theorem side_zero (v : o ≠ l) (h : z ∈ s₀.fibre (a - Serre.unit (some o))) :
    s₀.down l z = 0 :=
  s₀.absent (by simpa [Serre.unit] using p.height) (p.no_difference g v)
    (s₀.shift_down (s₀.pos_near p o) h l)

end Spectrum

end QINilpotent.PaperII.Higher

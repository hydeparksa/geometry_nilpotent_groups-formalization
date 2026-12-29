module

public import QINilpotent.PaperII.LastCut.Split

/-! A single quarter-turn on the short root space replaces the infinitesimal generator of the central circle. -/
@[expose] public section
namespace QINilpotent.PaperII.LastCut
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U R₀ : V →L[ℝ] V}

structure Turn (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) (μ α : T →ₗ[ℝ] ℝ)
    (U : V →L[ℝ] V) : Prop extends Based M Y μ α U where
  sq : Proportional M Y μ α (U*U) 1 (-1)
  conj : ∀ X, Based M Y μ α X → ∀ r : ℝ,
    (∀ Z ∈ rootSpace M T (-(α+α)), rot X Z = r • Z) →
    Proportional M Y μ α (X*U) (U*X) r

theorem turn_exists (d : ActivePair M Y μ α) (h : multiplicity M (α+α) = 1) :
    ∃ U, Turn M Y μ α U := by
  obtain ⟨Z,hZ⟩ := unit_exists d.long
  let z : rootSpace M T (-(α+α)) := ⟨Z,hZ.1⟩
  let s := d.toPair.system
  have n : z ≠ 0 := fun f => hZ.ne (congrArg Subtype.val f)
  have sq : s.J z * s.J z = -1 := s.square (show s.long.dot z z = 1 from hZ.2)
  have o : s.short.Orthogonal (s.J z) := by
    intro x y
    rw [s.skew z x (s.J z y),← mul_apply_eq_comp,sq,LinearMap.neg_apply,one_apply_eq_self,
      map_neg,neg_neg]
  obtain ⟨U,u,_,g⟩ := d.toPair.complex_linear h o n (Commute.refl _)
  have b := connected_based d u
  refine ⟨U,b,⟨b.mul b,connected_based d (principal_one _),?_⟩,?_⟩
  · intro A hA
    have e : action d.closed (principal_mul u u) α = -1 := by rw [action_mul d.closed u u α,g]; exact sq
    rw [rot_one,neg_one_smul]
    exact congrArg Subtype.val (DFunLike.congr_fun e (⟨A,hA⟩ : rootSpace M T (-α)))
  intro X m r l
  refine ⟨m.mul b,b.mul m,fun A hA => ?_⟩
  have f : m.normal.twist (α+α) = α+α := congrArg₂ (· + ·) m.root m.root
  have w : rootAction d.closed m.normal f z = r • z := Subtype.ext (l Z hZ.1)
  have t := (d.toPair.root_symmetry m.normal m.root f).intertwine z
  rw [w,map_smul,← g,smul_mul_assoc] at t
  rw [rot_mul,rot_mul]
  exact congrArg Subtype.val (DFunLike.congr_fun t (⟨A,hA⟩ : rootSpace M T (-α)))

end QINilpotent.PaperII.LastCut

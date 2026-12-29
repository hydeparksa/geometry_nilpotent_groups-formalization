module

public import QINilpotent.PaperII.Absolute.Ascent

/-! Highest-weight identification in the actual layers, including irreducibility over the complex numbers. -/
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
    {w₁ w₂ : ι → ℤ} {q₁ : ι → ℕ}
open Serre
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

structure HighestModule (s₀ : Spectrum d m) (n : ℕ) (q : ι → ℕ) : Prop where
  highest : ∃ z, SimpleTop s₀.down (s₀.level n) z ∧
    ∀ o, m.ρ.d (coroot (d.root o)).val z = (q o : ℝ) • z
  complex : AbsolutelySimple s₀.down (s₀.level n)

theorem horizontal_module (f : Frame (fullGroup H.horizontal) Y μ x) (t : d.label = q₁) :
    s₀.HighestModule 0 q₁ := by
  refine ⟨⟨_,s₀.simple_first f,?_⟩,(s₀.simple_first f).absolute⟩
  intro o
  rw [← t,d.label_eq,s₀.on_first (d.torus.le (coroot (d.root o)).property),
    mem_hSpace.mp f.top,map_smul]

theorem internal_module (c : s₀.Contents n a R₁ j k) (t : HighestLabel d.matrix R₁ w₁ q₁) :
    s₀.HighestModule n q₁ := by
  have b := c.table.lower _ t.mem
  obtain ⟨z,m,u⟩ := (Submodule.ne_bot_iff _).mp b.2
  have l (o) : ¬s₀.present (offset a w₁ - unit (some o)) := by
    rw [← offset_up]
    exact fun h => (t.peak o).2 ((c.table.upper h).resolve_left (t.peak o).1)
  have f := s₀.simple_of_lines ((offset_none _ _).trans c.degree) b
    (c.table.real b t.nonzero) l (fun _ => s₀.detected_off c.table c.detected t) m u
  refine ⟨⟨_,f,?_⟩,f.absolute⟩
  intro o
  rw [mem_weight_rep.mp (s₀.character b.1 m),d.label_mark,c.table.centre.offset_mark,
    t.label,Int.cast_neg,neg_neg,Int.cast_natCast]

end Spectrum

end QINilpotent.PaperII.Higher

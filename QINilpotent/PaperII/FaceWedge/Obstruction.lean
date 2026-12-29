module

public import QINilpotent.PaperII.FaceWedge.Parity

/-! The common obstruction for the five rows. Only the multidegrees, parity and stabiliser remain to be checked. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut WallClass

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
    {p : Ramp ι} {F₀ : Finset (Option ι → ℤ)}
    {s₀ : Spectrum d m}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}

namespace Selection
variable (v₀ : Selection s₀ p F₀)
include v₀

theorem obstruction (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (r : 0 < p.slope) (u : Seed d p a C) (k : 0 ≤ a none) (t : total F₀+a = b)
    (h : 0 ≤ b) (w : ∀ i, Even (b i))
    (l : SeparatesNodes (fullGroup H.horizontal) Y (Set.range d.root) (d.loss b))
    (v : ∃ o, Serre.mark d.matrix (some o) b ≠ 0) : False := by
  have g := v₀.cycle u k
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (show n + finrank ℝ (d.plus p) ≠ 0 by have := v₀.positive r; omega)
  rw [hj,t] at g
  obtain ⟨_,q⟩ := g
  obtain ⟨a₁,a₂⟩ := volume_parity d h w
  obtain ⟨o,hv⟩ := v
  have e := (f.simple_sign d.subset a₁ a₂ l q (no_test r₀)).2 _ ⟨o,rfl⟩
  have z : ((b none).toNat:ℝ) = b none := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ b none from h none)
  rw [z] at e
  have t := d.label_mark b o
  rw [Listing.character,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,e,
    eq_comm,neg_eq_zero,Int.cast_eq_zero] at t
  exact hv t

theorem scalar_obstruction (f : Frame (fullGroup H.horizontal) Y μ x)
    (r₀ : Reduction.Reduced H vol B) (r : 0 < p.slope) (t : total F₀ = b)
    (h : ∀ i, 0 < b i) (w : ∀ i, Even (b i))
    (l : SeparatesNodes (fullGroup H.horizontal) Y (Set.range d.root) (d.loss b))
    (v : ∃ o, Serre.mark d.matrix (some o) b ≠ 0) : False :=
  v₀.obstruction f r₀ r (scalar d p) le_rfl ((add_zero _).trans t) (fun i => (h i).le) w l v

end Selection

end QINilpotent.PaperII.Higher

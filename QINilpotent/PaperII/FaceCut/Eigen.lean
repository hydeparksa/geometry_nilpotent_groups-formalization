module

public import QINilpotent.PaperII.FaceCut.Ramp

/-! The common eigenspaces for the grading, torus and chosen cut. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut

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
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem torus_scalar (k : 0 < a none) (h : u ∈ s₀.space a) (Z : T) :
    extend H (flow Z.val 1) u = Real.exp (d.character a Z) • u := by
  obtain ⟨z,rfl⟩ := m.map.surjective u
  have v := d.torus.le Z.property
  have g : m.ρ.d Z.val z = d.character a Z • z :=
    mem_weight_rep.mp (s₀.character k (s₀.mem_fibre.mpr h)) Z
  rw [m.intertwine (d.closed.line v 1),m.ρ.line d.closed v,flow_eigen g,one_mul,map_smul]

theorem in_leaf (k : 0 < a none) (h : u ∈ s₀.space a) :
    u ∈ leafSpace e i d.face :=
  mem_algebraSpan (s₀.mem (n := (a none-1).toNat) (by omega) h)

theorem graded_scalar (k : 0 < a none) (h : u ∈ s₀.space a) (g : 0 < r) :
    D.linear e r u = r^(a none).toNat • u := by
  obtain ⟨n,v⟩ : ∃ n : ℕ, a none = (n:ℤ)+1 := ⟨(a none-1).toNat,by omega⟩
  rw [H.weight (stratum_restrict e i d.face n (s₀.mem v h)) g,show (a none).toNat = n+1 by omega]

theorem cut_scalar (p : Ramp ι) (k : 0 < a none) (h : u ∈ s₀.space a) :
    u ∈ eig (d.cut p) (p.score a) := by
  rw [mem_eig,Listing.cut,shift,extend_scalar H (d.closed.line (d.torus.le (d.axis p).property) 1)
    (Real.exp_pos _),mul_apply_eq_comp,s₀.torus_scalar k h,map_smul,
    s₀.graded_scalar k h (Real.exp_pos _),smul_smul,← Real.exp_natCast_mul,← Real.exp_add,
    d.on_axis,show ((a none).toNat:ℝ) = a none by exact_mod_cast Int.toNat_of_nonneg k.le,add_comm]

end Spectrum

end QINilpotent.PaperII.Higher

module

public import QINilpotent.PaperII.SymbolLossRelation.Range

/-! Degree and loss of every highest class with a non-trivial derived action. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type uv} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable (g : Generated (fullGroup H.horizontal) Y μ)

def Profile (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) (m : ℕ) :=
  ∀ ⦃q δ⦄, Occurs H μ q δ → m ≤ q ∧ (δ ∈ nodes (fullGroup H.horizontal) Y → q = m)

include g

theorem Quadratic.profile (d : Line Y μ) (h : Quadratic H Y μ) : Profile H Y μ 2 := by
  intro q δ o
  obtain ⟨B,b,n⟩ := o.witness
  exact ⟨two_minimum g b n, fun s => o.quadratic g d h s⟩

theorem Cubic.profile (d : Line Y μ) (full : Full H) (h : Cubic H Y μ) : Profile H Y μ 3 := by
  intro q δ o
  refine ⟨?_,fun s => o.cubic g d full h s⟩
  obtain ⟨B,b,a,w⟩ := o
  have n : B ≠ 0 := fun p => w (p.symm ▸ (boundaries H 1 q).zero_mem)
  have l := two_minimum g b n
  have : q ≠ 2 := by
    rintro rfl
    exact n (full.two g b a)
  omega

variable [IsIsometricSMul G G] (line₀ : Line Y μ) (bad : ¬ globalAffinity D)
include line₀ bad

theorem Peak.profile {m : ℕ} (p : Profile H Y μ m) (t : Peak R Y μ δ r) :
    q = m ∧ δ ∈ nodes (fullGroup H.horizontal) Y := by
  obtain ⟨j,κ,b,_,s,_,o,f⟩ := terminal g line₀ bad t
  have l := (p (t.occurs g)).1
  have v := (p o).2 s
  rw [f (by omega)]
  exact ⟨by omega,s⟩

theorem highest (h : Quadratic H Y μ) (b : Pure H μ 2 δ B₂)
    (a : Cycle e B₂) (s : SimpleFixed H Y B₂) (n : B₂ ≠ 0)
    (pos : ∃ Z : T, Z.val ∈ derived (alg (fullGroup H.horizontal)) ∧ 0 < 2 * μ Z - δ Z) :
    δ ∈ nodes (fullGroup H.horizontal) Y := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology g.polar 1 2
  have t := class_weight (R := R) g b a
  have v : R.cls ⟨B₂,a,b.1⟩ ≠ 0 := fun p => n (boundaries_two g b ((R.kernel _).mp p))
  obtain ⟨Z,z,m⟩ := pos
  have active := NontrivialOn.of_positive R t v z (by rw [label_apply]; norm_num; exact sub_pos.mp m)
  have p := Peak.mk t (simple_fixed g ⟨a,b.1⟩ s) active
  exact (p.profile g line₀ bad (h.profile g line₀)).2

end SymbolLoss

end QINilpotent.PaperII

module

public import QINilpotent.PaperII.SymbolComplexTop.Sample
public import QINilpotent.PaperII.SymbolComplexSample.Orbit

/-! A largest terminal weight among pairs meeting the prescribed horizontal line. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {w : Dual ℂ (Vec (Chain L n))} {U : Chain L n →ₗ[ℝ] Bundle H}
    (f : Spectrum K.hor) (g : Spectrum (K.ch n))

def Seen (U : Chain L n →ₗ[ℝ] Bundle H) (x : Vec V) (j : Ix (Chain L n)) :=
  ∃ ξ w, CharH H U ξ w ∧ ξ x ≠ 0 ∧ w (g.basis j) ≠ 0

def Bound (U : Chain L n →ₗ[ℝ] Bundle H) (x : Vec V) (θ : ι → ℝ) :=
  ∀ j, Seen g U x j → g.wt j K.dir ≤ θ K.dir

theorem maximal_seen (a : Absolute H) (c : Covariant H U) (t : CharH H U ξ w)
    (u : v' ≠ 0) (p : ξ ≠ 0) (l : w ≠ 0) :
    ∃ j, Seen g U v' j ∧ Bound g U v' (g.wt j) := by
  classical
  let L₀ := Finset.univ.filter (Seen g U v')
  have e : L₀.Nonempty := by
    obtain ⟨X,m,k⟩ := translate_nonzero a u p
    have z := crow_nonzero H l m
    by_contra b
    apply z
    apply g.test
    intro j
    by_contra d
    exact b ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,_,translate_char c t m,k,d⟩⟩
  obtain ⟨j,t,d⟩ := Finset.exists_max_image _ (fun j => g.wt j K.dir) e
  exact ⟨j,(Finset.mem_filter.mp t).2,fun j s => d _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s⟩)⟩

theorem component (w : Dual ℂ (Vec (Chain L n))) (θ : ι → ℝ) :
    ∃ z, RowEig (K.ch n) θ z ∧ ∀ j, g.wt j = θ → z (g.basis j) = w (g.basis j) := by
  classical
  let z := g.basis.constr ℂ (fun j => if g.wt j = θ then w (g.basis j) else 0)
  refine ⟨z,g.eigen_row _ ?_,?_⟩
  · intro j p
    unfold z; rw [Basis.constr_basis]; simp [p]
  intro j p
  unfold z; rw [Basis.constr_basis]; simp [p]

end SymbolComplex

end QINilpotent.PaperII

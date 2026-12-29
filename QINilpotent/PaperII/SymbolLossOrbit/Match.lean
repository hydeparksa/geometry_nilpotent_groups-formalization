module

public import QINilpotent.PaperII.SymbolLossOrbit.Transport

/-! The only highest losses meeting the full orbit of a highest class are the chamber translates of its loss. -/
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
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}

open NormedSpace

theorem same_loss (g : Generated (fullGroup H.horizontal) Y μ)
    (k : R.Highest Y μ δ w) (t : r ∈ weight (R.ρ.axis T) (label q μ κ)) (m : w r ≠ 0) :
    δ = κ := by
  apply LinearMap.ext
  intro Z
  have e := k.eigen Z r
  rw [(loss_eigen g).mp t,map_smul] at e
  exact neg_injective (Real.exp_injective (smul_left_injective ℝ m e.symm))

theorem same_principal (g : Generated (fullGroup H.horizontal) Y μ)
    (k : R.Highest Y μ δ w) (t : r ∈ weight (R.ρ.axis T) (label q μ κ))
    (h : Killed R Y r) (u : U ∈ principal (fullGroup H.horizontal)) (m : w (R.ρ.act U r) ≠ 0) :
    δ = κ := by
  by_contra v
  apply m
  refine R.ρ.vector_linear g.closed (M := w.ker) ?_ u
  filter_upwards [local_triangular g.torus g.closed g.regular] with P d
  intro b
  obtain ⟨A,a,B,x,C,c,rfl⟩ := d b
  have f := g.closed.exp_mem (raising_le _ _ a)
  have l := g.closed.exp_mem x.1
  have e : R.ρ.d B ∈ preserving (weight (R.ρ.axis T) (label q μ κ)) := by
    intro z t
    have r := Rep.shift g.torus g.closed x t
    rwa [add_zero] at r
  rw [LinearMap.mem_ker,R.ρ.mul (operators_mul f l) (g.closed.exp_mem (raising_le _ _ c)),
    R.ρ.mul f l]
  change w (R.ρ.act (exp A) (R.ρ.act (exp B) (R.ρ.act (exp C) r))) = 0
  rw [h.fixed g c,k.fixed _ a,R.ρ.exponential g.closed x.1]
  exact of_not_not fun z => v (same_loss g k (preserves_exp e r t) z)

theorem orbit_match (g : Generated (fullGroup H.horizontal) Y μ)
    (k : R.Highest Y μ δ w) (t : Peak R Y μ κ r)
    (u : U ∈ operators (fullGroup H.horizontal)) (m : w (R.ρ.act U r) ≠ 0) :
    ∃ B, ∃ a : B ∈ operators (Mstar (fullGroup H.horizontal) Y),
      δ = (mem_Mstar.mp a).1.twist κ := by
  obtain ⟨A,p,B,b,e⟩ := g.torus.factors g.closed g.polar g.regular u
  rw [e,R.ρ.mul (principal_sub _ p) (mem_K.mp (mem_Mstar.mp b).1.orthogonal).1] at m
  exact ⟨B,b,same_principal g k (rotate_weight g b t.wt) (rotate_killed g b t.killed) p m⟩

end SymbolLoss

end QINilpotent.PaperII

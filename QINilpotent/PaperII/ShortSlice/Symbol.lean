module

public import QINilpotent.PaperII.ShortSlice.Weights

/-! Both terms of the Chevalley–Eilenberg symbol add the same height. A bracket in a slot adds the height of the inserted vector to that of the slot. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep M W} {f : Alt U W k} {z : W}


open Function

theorem height_update (r : Fin k → ℕ) (j : Fin k) (n : ℕ) :
    ∑ i, update r j (n+r j) i = (∑ i, r i) + n := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ _),Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ r (Finset.mem_univ j)]
  omega

namespace Parameters
variable (d : Parameters M D α U)

theorem symbol_weight (a : f ∈ d.space ρ ν k) (h : u ∈ d.band n)
    {r : Fin k → ℕ} {v : Fin k → U} (p : ∀ j, v j ∈ d.band (r j)) (s : ℝ) :
    Exterior.symbol (d.R ρ) d.bracket s f u v ∈
      weight (ρ.axis T) (ν + ((∑ i, r i) + n) • α) := by
  rw [Exterior.symbol_apply]
  apply Submodule.add_mem
  · have t := d.torus.adj_root d.closed d.polar (d.mem_band.mp h)
    rw [neg_neg] at t
    rw [add_smul,← add_assoc]
    exact Rep.shift d.torus d.closed t (a.1 r v p)
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  have g : ∀ i, update v j (d.bracket u (v j)) i ∈ d.band (update r j (n+r j) i) := by
    intro i
    by_cases q : i = j
    · simpa only [q,update_self] using d.band_bracket h (p j)
    simpa only [update_of_ne q] using p i
  have t := a.1 _ _ g
  rwa [height_update] at t

theorem symbol_equivariant (a : f ∈ d.space ρ ν k) (h : A ∈ operators (Mstar M D))
    (u : U) (v : Fin k → U) (s : ℝ) :
    ρ.act A (Exterior.symbol (d.R ρ) d.bracket s f u v) =
      Exterior.symbol (d.R ρ) d.bracket s f (d.change A u) (d.change A ∘ v) := by
  rw [Exterior.symbol_apply,Exterior.symbol_apply,map_add,map_smul,map_sum,← d.R_change ρ h]
  have z (w) : ρ.act A (f w) = f (d.change A ∘ w) := a.2 A h w
  rw [z]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [z,Function.comp_apply,d.change_bracket h]
  apply congrArg f
  funext l
  by_cases q : l = j
  · simp [q]
  simp [update_of_ne q]

end Parameters

end QINilpotent.PaperII.Short

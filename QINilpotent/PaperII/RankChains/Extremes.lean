module

public import QINilpotent.PaperII.RankChains.Boundary

/-! The two endpoint terms in CE cancellation vanish in positive ordinary degree. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut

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
    {C : Chain L n}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)

theorem no_zero (p : 0 < j) : d.cells j t 0 k = ⊥ := by
  apply bot_unique
  intro F h
  apply (Submodule.mem_bot ℝ).mpr
  apply AlternatingMap.ext
  intro r
  have a : (1:ℝ) < 2 := by norm_num
  have b := (h.1 r).1 2 (by norm_num)
  rw [fixed_chain.mp (empty_fixed (D.linear e 2) (show F r ∈ ⊤ from Submodule.mem_top))] at b
  change F r = 0
  by_contra v
  exact (one_lt_pow₀ a p.ne').ne
    (smul_left_injective ℝ (M := Chain L 0) v (by dsimp only; rw [one_smul]; exact b))

theorem bottom (p : 0 < j) : d.exactMaps j t 0 k = ⊥ := by
  apply bot_unique
  intro F h
  rw [← d.no_zero (k := k) (t := t) p]
  exact (d.exact_iff.mp h).1

theorem top : d.exactMaps j t (finrank ℝ L) k = ⊥ := by
  apply bot_unique
  rintro _ ⟨g,_,rfl⟩
  have : Subsingleton (Chain L (finrank ℝ L + 1)) :=
    (Module.finrank_zero_iff (R:=ℝ)).mp (by
      rw [Euler.chain_finrank,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)])
  have z : g = 0 := AlternatingMap.ext fun _ => Subsingleton.elim _ _
  rw [z,map_zero]
  exact (Submodule.mem_bot ℝ).mpr rfl

end Data

end QINilpotent.PaperII.RankOne

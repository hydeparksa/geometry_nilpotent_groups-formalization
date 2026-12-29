module

public import QINilpotent.PaperII.SymbolCohomologyLong.First

/-! Injectivity of the connecting action on first cohomology in degrees at least two. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}
variable {η : Dual ℂ (Vec V)} {m r : ℕ}

variable (s : ρ u = 1)


theorem ambient_closed (l : cocycles H ρ 0 (q+1))
    (h : N H s 0 q (cls H ρ 0 (q+1) l) = 0) : l.val ∈ cocycles H 0 0 (q+1) := by
  apply closed_iff.mpr
  intro C t
  have v := ((connecting H s 0 q).on_zero l).mp h _ (one_cycle (cap_domain ρ t) rfl)
  change l.val (connect H u 0 (capMap H ρ 1 C)) = 0 at v
  have z := closed_iff.mp l.property _ (difference_domain s t)
  rw [map_sub,map_sub] at z
  rw [connect_apply,map_neg,neg_eq_zero] at v
  rwa [v,sub_zero] at z

theorem N_injective (H : Stratified e D i c) (d : q ≠ 0) :
    Function.Injective (N H s 0 q) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro z t
  obtain ⟨l,rfl⟩ := (coboundaries H ρ 0 (q+1)).mkQ_surjective z
  rw [Submodule.mem_bot]
  let w : cocycles H 0 0 (q+1) := ⟨l.val,ambient_closed s l t⟩
  have v := first_zero H (show q+1≠1 by omega) (cls H 0 0 (q+1) w)
  exact (zero_iff _).mpr (fun B h => (zero_iff w).mp v _ (cycles_sub h))

end SymbolComplex.Cohom

end QINilpotent.PaperII

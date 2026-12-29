module

public import QINilpotent.PaperII.SymbolCohomologyChains.Decomposition
public import QINilpotent.PaperII.SymbolCohomologyLong.Isomorphism

/-! The first homology of the ambient algebra is concentrated in degree one. -/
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


omit [FiniteDimensional ℝ V]

theorem point_onto : Function.Surjective (point (L := L)) := by
  apply LinearMap.range_eq_top.mp
  apply chains_top
  intro v
  have t : ![v 0] = v := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  exact ⟨inc (v 0),by rw [point,base_inc,SymbolLoss.point_eq,t]⟩

theorem first_higher (H : Stratified e D i c) (d : q ≠ 1) (B : Vec (Chain L 1))
    (t : B ∈ degree e D 1 q) : B ∈ boundariesC H 0 0 q := by
  obtain ⟨x,rfl⟩ := point_onto B
  let S := (boundariesC H 0 0 q).comap ((base (cut H 1 q)).comp point)
  have e : S = ⊤ := by
    refine generate_lie S ?_ ?_ H
    · intro u
      change base (cut H 1 q) (point (base i u)) ∈ boundariesC H 0 0 q
      rw [cut_offC H (point_degree H (layer_first _ _ u)) (Ne.symm d)]
      exact Submodule.zero_mem _
    intro x _ y _
    change base (cut H 1 q) (point (bracketC e x y)) ∈ boundariesC H 0 0 q
    refine ⟨-base (cut H 2 q) (pair x y),?_,?_⟩
    · rw [full_domain]
      exact Submodule.neg_mem _ (cut_mem _ _ _)
    rw [map_neg,← cut_bd,pair_bd,map_neg,neg_neg]
  have z : base (cut H 1 q) (point x) ∈ boundariesC H 0 0 q :=
    show x ∈ S by rw [e];trivial
  rwa [(degree_cut H).mp t] at z

theorem first_zero (H : Stratified e D i c) (d : q ≠ 1) (z : Classes H 0 0 q) : z = 0 := by
  obtain ⟨l,rfl⟩ := (coboundaries H 0 0 q).mkQ_surjective z
  exact (zero_iff _).mpr fun _ t => (Submodule.mem_dualAnnihilator _).mp l.property _
    (first_higher H d _ t.1.1)

theorem one_cycle (t : B ∈ domain H ρ n q) (h : n = 0) : B ∈ cyclesC H ρ n q := by
  subst n
  exact ⟨t,bd_one H _⟩

end SymbolComplex.Cohom

end QINilpotent.PaperII

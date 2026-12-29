module

public import QINilpotent.PaperII.SymbolCohomologyLong.Chains

/-! The image of the connecting action equals the kernel of wedging with the horizontal class. -/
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


noncomputable def connecting (H : Stratified e D i c) (s : ρ u = 1) (n q : ℕ) :
    Pull H ρ n (q+1) ρ n q :=
  ⟨connect H u n,fun _ => connect_cycles s,fun _ => connect_boundaries s⟩

noncomputable abbrev N (H : Stratified e D i c) (s : ρ u = 1) (n q : ℕ) :=
  (connecting H s n q).cohom

theorem N_point (l : cocycles H ρ 0 (q+1)) (y : Vec L) :
    ((connecting H s 0 q).closed l).val (point y) = l.val (point (bracketC e (base i u) y)) :=
  congrArg l.val (connect_pair H u y)

theorem wedge_N (v : Classes H ρ n (q+1)) : wedgeBy H ρ n q (N H s n q v) = 0 := by
  obtain ⟨l,rfl⟩ := (coboundaries H ρ n (q+1)).mkQ_surjective v
  rw [N,Pull.on_class,wedgeBy,Pull.on_zero]
  intro C t
  change l.val (connect H u n (capMap H ρ (n+1) C)) = 0
  have b := closed_iff.mp l.property _ (difference_domain s t.1)
  rw [map_sub,(in_cycles.mp t).2,zero_sub] at b
  rw [connect_apply]
  exact b

theorem of_wedge_zero (l : cocycles H ρ n q) (t : wedgeBy H ρ n q (cls H ρ n q l) = 0) :
    cls H ρ n q l ∈ (N H s n q).range := by
  obtain ⟨f,w⟩ := (primitive_iff ((wedgeMap H ρ n q).closed l)).mp t
  have r (C : Vec (Chain L (n+2))) (d : C ∈ domain H 0 (n+1) (q+1)) :
      l.val (capMap H ρ _ C) = f (bd H (n+1) C) := w C d
  have c : -f ∈ cocycles H ρ n (q+1) := by
    refine closed_iff.mpr (fun C d => ?_)
    rw [LinearMap.neg_apply,← r C (domain_sub d),(in_domain.mp d).2,map_zero,neg_zero]
  refine ⟨cls H ρ n _ ⟨_,c⟩,?_⟩
  rw [N,Pull.on_class,equal_iff]
  intro B t
  change (-f) (connect H u n B) = l.val B
  rw [LinearMap.neg_apply,connect_apply,map_neg,neg_neg,← r _ (insert_domain u t.1),
    cap_insert s t.1]

theorem range_N (H : Stratified e D i c) (n q : ℕ) :
    (N H s n q).range = (wedgeBy H ρ n q).ker := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact wedge_N s v
  intro z t
  obtain ⟨l,rfl⟩ := (coboundaries H ρ n q).mkQ_surjective z
  exact of_wedge_zero s l t

end SymbolComplex.Cohom

end QINilpotent.PaperII

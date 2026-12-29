module

public import QINilpotent.PaperII.SymbolCohomologyFirst.Point

/-! The first weight space of ideal cohomology is the horizontal dual modulo the defining line. -/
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

noncomputable def coordinate (H : Stratified e D i c) :
    Dual ℂ (Vec V) →ₗ[ℂ] Cochain L 1 :=
  (points L).symm.toLinearMap.dualMap.comp (cov H)

omit [FiniteDimensional ℝ V]

theorem coordinate_point (H : Stratified e D i c) (l : Dual ℂ (Vec V)) (x : Vec L) :
    coordinate H l (point x) = cov H l x := by
  change cov H l ((points L).symm (point x)) = _
  rw [points_apply]

theorem coordinate_closed (H : Stratified e D i c) (ρ l : Dual ℂ (Vec V)) :
    coordinate H l ∈ cocycles H ρ 0 1 := by
  have t : (coordinate H l).comp (bd H 1) = 0 := by
    apply LinearMap.ker_eq_top.mp
    apply pair_top
    intro x y
    rw [LinearMap.mem_ker,LinearMap.comp_apply,pair_bd,map_neg,coordinate_point,cov_bracket,
      neg_zero]
  exact closed_iff.mpr (fun z _ => LinearMap.congr_fun t z)

noncomputable def horizontal (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) :=
  (cls H ρ 0 1).comp ((coordinate H).codRestrict _ (coordinate_closed H ρ))

theorem horizontal_onto (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) :
    Function.Surjective (horizontal H ρ) := by
  intro z
  obtain ⟨l,rfl⟩ := (coboundaries H ρ 0 1).mkQ_surjective z
  let a := l.val.comp (point.comp (base i))
  refine ⟨a,(equal_iff _ _).mpr ?_⟩
  intro B t
  obtain ⟨x,rfl⟩ := horizontal_point H t.1.1
  change coordinate H a (point (base i x)) = _
  rw [coordinate_point,cov_inc]
  rfl

theorem horizontal_ker (s : ρ u = 1) (H : Stratified e D i c) :
    (horizontal H ρ).ker = ℂ ∙ ρ := by
  apply le_antisymm
  · intro l t
    have d := (zero_iff _).mp (LinearMap.mem_ker.mp t)
    refine Submodule.mem_span_singleton.mpr ⟨l u,LinearMap.ext (fun v => ?_)⟩
    have m : ρ (v - ρ v • u) = 0 := by rw [map_sub,map_smul,s,smul_eq_mul,mul_one,sub_self]
    have w : coordinate H l (point (base i (v - ρ v • u))) = 0 := d _ (top_cycle H m)
    rw [coordinate_point,cov_inc,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at w
    rw [LinearMap.smul_apply,smul_eq_mul,mul_comm,w]
  refine Submodule.span_le.mpr ?_
  intro x t
  have e := Set.mem_singleton_iff.mp t
  subst x
  apply (zero_iff _).mpr
  intro B t
  obtain ⟨x,rfl⟩ := point_onto B
  exact (coordinate_point H ρ x).trans (cap_point s H t.1.2)

noncomputable def horizontalEquiv (H : Stratified e D i c) (s : ρ u = 1) :
    (Dual ℂ (Vec V) ⧸ ℂ ∙ ρ) ≃ₗ[ℂ] Classes H ρ 0 1 :=
  (Submodule.quotEquivOfEq _ _ (horizontal_ker s H).symm).trans
    ((horizontal H ρ).quotKerEquivOfSurjective (horizontal_onto H ρ))

theorem horizontalEquiv_apply (H : Stratified e D i c) (s : ρ u = 1) (l : Dual ℂ (Vec V)) :
    horizontalEquiv H s (Submodule.Quotient.mk l) = horizontal H ρ l := by
  rw [horizontalEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end SymbolComplex.Cohom

end QINilpotent.PaperII

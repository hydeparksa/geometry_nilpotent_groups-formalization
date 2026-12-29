module

public import QINilpotent.PaperII.SymbolCohomologyAction.Algebra

/-! The commutator with the connecting operator is scalar modulo an inner action of the ideal. -/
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
variable {X Y : Vec (V →L[ℝ] V)} {r : ℂ}
    {ι : Type*} {K : ChamberC H ι} {μ θ : ι → ℝ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {R : Cohomology H n q M} {P : Gauge H n}
variable (a : Keeps H ρ X r) (s : ρ u = 1)


include a

theorem action_connect (B : Vec (Chain L (n+1))) :
    dc H (n+1) X (connect H u n B) - connect H u n (dc H (n+1) X B) - r • connect H u n B =
      -(bd H (n+1) (ins (n+1) (base i (dv H X u - r • u)) B)) := by
  rw [connect_apply,connect_apply,map_neg,← action_bd H a.1,action_ins H a.1]
  rw [map_sub,map_smul,action_i H a.1,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,map_add,map_sub,map_smul,smul_neg]
  abel

theorem inner_correction (t : B ∈ domain H ρ n q) :
    ins (n+1) (base i (dv H X u - r • u)) B ∈ domain H ρ (n+1) (q+1) := by
  have v : ρ (dv H X u - r • u) = 0 := by
    rw [map_sub,a.2,map_smul,smul_eq_mul,sub_self]
  refine ⟨insert_degree H _ t.1,?_⟩
  have d := con_ins (cov H ρ) (base i (dv H X u - r • u)) B
  rw [cov_inc,v,(show con _ _ B = 0 from t.2),map_zero,add_zero,zero_smul] at d
  exact d

theorem N_commutator (z : Classes H ρ n (q+1)) :
    N H s n q (a.act n (q+1) z) - a.act n q (N H s n q z) = r • N H s n q z := by
  obtain ⟨l,rfl⟩ := (coboundaries H ρ n (q+1)).mkQ_surjective z
  rw [← sub_eq_zero,N,Keeps.act,Keeps.act,Pull.on_class,Pull.on_class,Pull.on_class,Pull.on_class,
    ← map_sub,← map_smul,← map_sub,zero_iff]
  intro B t
  change l.val (dc H (n+1) X (connect H u n B)) -
    l.val (connect H u n (dc H (n+1) X B)) - r • l.val (connect H u n B) = 0
  rw [← map_sub,← map_smul,← map_sub,action_connect a,map_neg,closed_iff.mp l.property _
    (inner_correction a t.1),neg_zero]

omit a in
theorem N_commutes {X : Vec (V →L[ℝ] V)} (a : Keeps H ρ X 0) (z : Classes H ρ n (q+1)) :
    N H s n q (a.act n (q+1) z) = a.act n q (N H s n q z) :=
  sub_eq_zero.mp ((N_commutator a s z).trans (zero_smul ℂ _))

end SymbolComplex.Cohom

end QINilpotent.PaperII

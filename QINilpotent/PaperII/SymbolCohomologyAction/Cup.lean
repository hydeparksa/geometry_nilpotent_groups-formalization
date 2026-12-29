module

public import QINilpotent.PaperII.SymbolCohomologyAction.Connecting

/-! Restriction, the horizontal quotient and the weight shift under exterior multiplication. -/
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

theorem restrict_act (z : Classes H 0 n q) :
    restriction H ρ n q (act a.1 n q z) = a.act n q (restriction H ρ n q z) := by
  obtain ⟨l,rfl⟩ := (coboundaries H 0 n q).mkQ_surjective z
  rfl

theorem wedge_act (z : Classes H ρ n q) :
    act a.1 (n+1) (q+1) (wedgeBy H ρ n q z) =
      r • (wedgeBy H ρ n q z) + wedgeBy H ρ n q (a.act n q z) := by
  obtain ⟨l,rfl⟩ := (coboundaries H ρ n q).mkQ_surjective z
  rw [act,Keeps.act,Keeps.act,wedgeBy,Pull.on_class,Pull.on_class,Pull.on_class,Pull.on_class,
    ← map_smul,← map_add,equal_iff]
  intro C _
  change l.val (capMap H ρ _ (dc H _ X C)) = r • l.val (capMap H ρ _ C) +
    l.val (dc H _ X (capMap H ρ _ C))
  rw [a.cap,map_add,map_smul]

theorem product_act (z : Classes H 0 n q) :
    act a.1 (n+1) (q+1) (product H ρ n q z) =
      r • (product H ρ n q z) + product H ρ n q (act a.1 n q z) := by
  rw [product,LinearMap.comp_apply,LinearMap.comp_apply,wedge_act a,restrict_act a]

theorem horizontal_act (l : Dual ℂ (Vec V)) :
    a.act 0 1 (horizontal H ρ l) = horizontal H ρ (l.comp (dv H X)) := by
  rw [horizontal,LinearMap.comp_apply,LinearMap.comp_apply,Keeps.act,Pull.on_class,equal_iff]
  intro B _
  obtain ⟨x,rfl⟩ := point_onto B
  change coordinate H l (dc H 1 X (point x)) = coordinate H (l.comp (dv H X)) (point x)
  rw [← point_action H a.1,coordinate_point,coordinate_point]
  change l (base H.first (dl H X x)) = l (dv H X (base H.first x))
  rw [action_first H a.1]

omit a in
theorem N_weight (h : RowEig K.hor μ ρ) (z : Classes H ρ n (q+1))
    (v : ∀ j, (keeps_axis h j).act n (q+1) z = (θ j : ℂ) • z) (j : ι) :
    (keeps_axis h j).act n q (N H s n q z) = ((θ-μ) j : ℂ) • N H s n q z := by
  have t := N_commutator (keeps_axis h j) s z
  rw [v,map_smul] at t
  rw [Pi.sub_apply,Complex.ofReal_sub,sub_smul]
  exact eq_sub_iff_add_eq'.mpr (sub_eq_iff_eq_add.mp t).symm

omit a in
theorem wedge_weight (h : RowEig K.hor μ ρ) (z : Classes H ρ n q)
    (v : ∀ j, (keeps_axis h j).act n q z = (θ j : ℂ) • z) (j : ι) :
    act (K.in_alg j) (n+1) (q+1) (wedgeBy H ρ n q z) =
      ((μ+θ) j : ℂ) • wedgeBy H ρ n q z := by
  rw [wedge_act (keeps_axis h j),v,map_smul,Pi.add_apply,Complex.ofReal_add,add_smul]

end SymbolComplex.Cohom

end QINilpotent.PaperII

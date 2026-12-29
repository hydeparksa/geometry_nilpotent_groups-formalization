module

public import QINilpotent.PaperII.SymbolComplexVector.Dual

/-! Contraction and insertion on the complexified Chevalley–Eilenberg chains. -/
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
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}

noncomputable def insR (n : ℕ) : L →ₗ[ℝ] Chain L n →ₗ[ℝ] Chain L (n+1) where
  toFun := insertAt n
  map_add' x y := LinearMap.ext (insert_add x y)
  map_smul' t x := LinearMap.ext (insert_scale t x)

noncomputable def capR (n : ℕ) : Dual ℝ L →ₗ[ℝ] Chain L (n+1) →ₗ[ℝ] Chain L n where
  toFun α := cap α.toContinuousLinearMap n
  map_add' α β := by rw [map_add]; exact LinearMap.ext (cap_add _ _)
  map_smul' t α := by rw [map_smul]; exact LinearMap.ext (cap_scale _ _)

noncomputable def ins (n : ℕ) : Vec L →ₗ[ℂ] Vec (Chain L n) →ₗ[ℂ] Vec (Chain L (n+1)) :=
  base₂ (insR n)

noncomputable def con (n : ℕ) : Dual ℂ (Vec L) →ₗ[ℂ] Vec (Chain L (n+1)) →ₗ[ℂ] Vec (Chain L n) :=
  (base₂ (capR n)).comp (dualLift L)

theorem ins_inc (n : ℕ) (x : L) : ins n (inc x) = base (insertAt n x) :=
  base₂_inc (insR n) x

theorem con_co (n : ℕ) (α : Dual ℝ L) : con n (co α) = base (cap α.toContinuousLinearMap n) := by
  rw [con,LinearMap.comp_apply,dualLift_co,base₂_inc]
  rfl

noncomputable def cov (H : Stratified e D i c) : Dual ℂ (Vec V) →ₗ[ℂ] Dual ℂ (Vec L) :=
  (base H.first).dualMap

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem cov_co (H : Stratified e D i c) (l : Dual ℝ V) :
    cov H (co l) = co (l.comp H.first) := by
  apply base_ext
  intro x
  change co l (base H.first (inc x)) = _
  rw [base_inc,co_inc,co_inc]
  rfl

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem first_inc (H : Stratified e D i c) (u : Vec V) : base H.first (base i u) = u := by
  induction u using vec_induction with
  | real v => rw [base_inc,base_inc,H.first_incl]
  | add x y a b => rw [map_add,map_add,a,b]
  | mul t x a => rw [map_smul,map_smul,a]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem cov_inc (H : Stratified e D i c) (l : Dual ℂ (Vec V)) (v : Vec V) :
    cov H l (base i v) = l v := congrArg l (first_inc H v)

noncomputable abbrev bd (H : Stratified e D i c) (n : ℕ) : Vec (Chain L (n+1)) →ₗ[ℂ] Vec (Chain L n) :=
  base (boundaryMap H n)

omit [FiniteDimensional ℝ V] in
theorem bd_bd (H : Stratified e D i c) (C : Vec (Chain L (n+2))) :
    bd H n (bd H (n+1) C) = 0 := by
  induction C using vec_induction with
  | real v =>
    rw [bd,bd,base_inc,base_inc,(cycle_iff H).mp (boundary_cycle H _),map_zero]
  | add x y a b => rw [map_add,map_add,a,b,add_zero]
  | mul t x a => rw [map_smul,map_smul,a,smul_zero]

end SymbolComplex

end QINilpotent.PaperII

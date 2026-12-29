module

public import QINilpotent.PaperII.SymbolPresentationSplit.Theorem

/-! Equivariance of the Hopf isomorphism under the full graded group. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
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
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {ι : Type*} (K : ChamberC H ι) (R : Cohomology H 1 q M) (P : Gauge H 1)
    {A : V →L[ℝ] V}

theorem change_pair (H : Stratified e D i c) (A : V →L[ℝ] V) (x y : Vec L) :
    base (actC H 2 A) (pair x y) = pair (base (actL H A) x) (base (actL H A) y) := by
  induction x using vec_induction with
  | add v w p t => simp only [map_add,LinearMap.add_apply,p,t]
  | mul s u p => simp only [map_smul,LinearMap.smul_apply,p]
  | real v =>
    induction y using vec_induction with
    | add z t p b => simp only [map_add,p,b]
    | mul s z p => simp only [map_smul,p]
    | real w =>
      rw [pair,base₂_inc,base_inc,base_inc,base_inc,base_inc,base₂_inc,base_inc]
      exact congrArg inc (SymbolLoss.pair_push _ _ _)

theorem read_change (m : A ∈ operators (fullGroup H.horizontal)) (f : Free (Vec V)) :
    readout H (projectionClosed K R P) (substitution H (inc A) f) =
      base (actM R.ρ A) (readout H (projectionClosed K R P) f) := by
  have t : (R.project P).comp (actC H 2 A) = (actM R.ρ A).comp (R.project P) :=
    LinearMap.ext (R.project_op P m)
  obtain ⟨a,r,rfl⟩ := m
  induction f using free_induction with
  | gen u => rw [substitution_gen,read_gen,read_gen,map_zero]
  | zero => rw [map_zero,map_zero,map_zero]
  | add v w p d => rw [map_add,map_add,p,d,map_add,map_add]
  | mul s v p => rw [map_smul,map_smul,p,map_smul,map_smul]
  | bracket v w _ _ =>
    rw [LieHom.map_lie,read_lie,read_lie,change_evaluate H r,change_evaluate H r,
      ← change_pair,← LinearMap.comp_apply,← base_comp,t,base_comp,LinearMap.comp_apply]

theorem available (m : A ∈ operators (fullGroup H.horizontal)) : Mode.group.Available H (inc A) :=
  ⟨A,m,rfl⟩

noncomputable abbrev change (m : A ∈ operators (fullGroup H.horizontal)) (q : ℕ) :=
  Mode.onRelations H q (m := .group) (X' := inc A) (available m)

theorem hopf_group (m : A ∈ operators (fullGroup H.horizontal)) (z : Relations H q) :
    hopf K R P (change m q z) = base (actM R.ρ A) (hopf K R P z) := by
  obtain ⟨f,rfl⟩ := (smaller H q).mkQ_surjective z
  rw [change,Mode.onRelations_mk,hopf_mk,hopf_mk]
  exact read_change K R P m f.val

end SymbolComplex.Presentation

end QINilpotent.PaperII

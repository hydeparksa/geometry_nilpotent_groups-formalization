module

public import QINilpotent.PaperII.SymbolPresentationDescent.Nilpotent

/-! The full graded group acts by substitution on the complex free Lie algebra. -/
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
    {H : Stratified e D i c} {j k r q : ℕ}
    {X' Y' : Vec (V →L[ℝ] V)}
    {x y : Vec L} {f g : Free (Vec V)}
variable {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V}

noncomputable def substitution (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) :=
  lift ((generator (Vec V)).comp (dv H X))

theorem substitution_gen (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) (u : Vec V) :
    substitution H X (generator _ u) = generator _ (dv H X u) := lift_generator _ _

theorem substitution_part (H : Stratified e D i c) (X : Vec (V →L[ℝ] V))
    (v : f ∈ part (Vec V) q) : substitution H X f ∈ part (Vec V) q := by
  induction v using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul];exact Submodule.smul_mem _ _ a
  | mem u p =>
    change Monomial (Vec V) q u at p
    induction p with
    | single v => rw [substitution_gen]; exact part_one _
    | bracket _ _ a b => rw [LieHom.map_lie];exact part_bracket a b

theorem change_bracket (H : Stratified e D i c) (m : a ∈ fullGroup H.horizontal)
    (x y : Vec L) : base (actL H (operator a)) (bracketC e x y) =
      bracketC e (base (actL H (operator a)) x) (base (actL H (operator a)) y) := by
  induction x using vec_induction with
  | add u v p q => simp only [map_add,LinearMap.add_apply,p,q]
  | mul t u p => simp only [map_smul,LinearMap.smul_apply,p]
  | real u =>
    induction y using vec_induction with
    | add z t p q => simp only [map_add,p,q]
    | mul t z p => simp only [map_smul,p]
    | real v =>
      rw [bracketC,base₂_inc,base_inc,base_inc,base_inc,base_inc,base₂_inc,base_inc]
      exact congrArg inc (Homology.bracket (extend_realises H m) u v)

theorem change_generator (H : Stratified e D i c) (m : a ∈ fullGroup H.horizontal)
    (u : Vec V) : base i (dv H (inc (operator a)) u) = base (actL H (operator a)) (base i u) := by
  rw [dv_inc]
  induction u using vec_induction with
  | add u v p q => simp only [map_add,p,q]
  | mul t u p => simp only [map_smul,p]
  | real u =>
    rw [base_inc,base_inc,base_inc,base_inc]
    exact congrArg inc ((lifts (extend_realises H m)).first u).symm

theorem change_evaluate (H : Stratified e D i c) (m : a ∈ fullGroup H.horizontal)
    (f : Free (Vec V)) :
    evaluate H (substitution H (inc (operator a)) f) = base (actL H (operator a)) (evaluate H f) := by
  induction f using free_induction with
  | gen u => rw [substitution_gen,eval_gen,eval_gen,change_generator H m]
  | zero => simp
  | add u v p q => rw [map_add,map_add,p,q,map_add,map_add]
  | mul t u p => rw [map_smul,map_smul,p,map_smul,map_smul]
  | bracket u v p q => rw [LieHom.map_lie,eval_lie,p,q,eval_lie,change_bracket H m]

theorem substitution_ideal (H : Stratified e D i c) (m : A ∈ operators (fullGroup H.horizontal))
    (u : f ∈ ideal H) : substitution H (inc A) f ∈ ideal H := by
  obtain ⟨a,t,rfl⟩ := m
  rw [mem_ideal,change_evaluate H t,mem_ideal.mp u,map_zero]

theorem substitution_brackets (H : Stratified e D i c) (m : A ∈ operators (fullGroup H.horizontal))
    (u : f ∈ brackets H) : substitution H (inc A) f ∈ brackets H := by
  rw [mem_brackets] at u
  induction u using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem (brackets H).toSubmodule
  | add _ _ _ _ p t => rw [map_add]; exact (brackets H).toSubmodule.add_mem p t
  | smul _ _ _ t => rw [map_smul]; exact (brackets H).toSubmodule.smul_mem _ t
  | mem _ v =>
    obtain ⟨x,y,t,rfl⟩ := v
    rw [LieHom.map_lie]
    exact bracket_mem (substitution_ideal H m t) _

end SymbolComplex.Presentation

end QINilpotent.PaperII

module

public import QINilpotent.PaperII.SymbolTestElimination.Restriction
public import QINilpotent.PaperII.Polynomial.Horizontal
public import QINilpotent.PaperII.Weak.LocalPairing

/-! All graded changes of frame at once. The weak derivative in the
coordinate a uses the vector aX. Right translation on the frame index then
intertwines the operators, with no change of the measure on the source. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}

open FiniteType

abbrev Bundle (H : Stratified e D i c) :=
  (fullGroup H.horizontal) → Functional e univ

noncomputable abbrev lift (a : fullGroup H.horizontal) := extend H (operator a.val)

theorem lift_mul (a b : fullGroup H.horizontal) : lift (a*b) = lift a * lift b :=
  extend_mul H (mem_operators.mpr a.property) (mem_operators.mpr b.property)

theorem lift_one (H : Stratified e D i c) :
    lift (1 : fullGroup H.horizontal) = 1 := extend_one H

theorem realised (a : fullGroup H.horizontal) : Realises H a.val (lift a) :=
  extend_realises H a.property

noncomputable def act (H : Stratified e D i c) : L →ₗ[ℝ] End ℂ (Bundle H) where
  toFun x := {
    toFun := fun u a => weakField (stratifiedLaw H) univ (lift a x) (u a)
    map_add' := fun u v => funext fun a => map_add _ _ _
    map_smul' := fun t u => funext fun a => map_smul _ t _ }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro u
    funext a
    change weakField (stratifiedLaw H) univ (lift a (x+y)) (u a) = _
    rw [map_add,map_add]
    rfl
  map_smul' := by
    intro t x
    apply LinearMap.ext
    intro u
    funext a
    change weakField (stratifiedLaw H) univ (lift a (t • x)) (u a) = _
    rw [map_smul,map_smul]
    rfl

theorem act_apply (x : L) (u : Bundle H) (a : fullGroup H.horizontal) :
    act H x u a = weakField (stratifiedLaw H) univ (lift a x) (u a) := rfl

theorem act_brackets (H : Stratified e D i c) : Brackets e (act H) := by
  intro x y u
  funext a
  rw [Pi.sub_apply,act_apply,Homology.bracket (realised a),Weak.commutator H]
  rfl

theorem act_central (H : Stratified e D i c) : central (act H) H.triangular.depth := by
  have eq (k : ℕ) (w : Fin (k+1) → L) (a : fullGroup H.horizontal) (u : Bundle H) :
      nested (act H) k w u a =
        nested (weakField (stratifiedLaw H) univ) k (lift a ∘ w) (u a) := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      rw [nested,nested,LinearMap.sub_apply,LinearMap.sub_apply,Pi.sub_apply]
      simp only [mul_apply_eq_comp,act_apply,ih]
      rfl
  intro x w
  apply LinearMap.ext
  intro u
  funext a
  change act H x (nested (act H) _ w u) a = nested (act H) _ w (act H x u) a
  rw [act_apply,eq,eq,act_apply]
  exact LinearMap.congr_fun
    ((central_field (stratifiedLaw H) H.triangular univ) (lift a x) (lift a ∘ w)).eq (u a)

end SymbolTest

end QINilpotent.PaperII

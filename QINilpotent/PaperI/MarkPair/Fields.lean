module

public import QINilpotent.PaperI.CutGraph.Rule
public import QINilpotent.PaperI.MarkedLift

/-! A finite-dimensional field is a linear assignment of its scalar rows. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology
open scoped RealInnerProductSpace

variable {E U V W Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]

abbrev Values (U E : Type*) [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Dual ℝ U →ₗ[ℝ] E

noncomputable def simple (v : U) (x : E) : Values U E :=
  (LinearMap.toSpanSingleton ℝ E x).comp (Dual.eval ℝ U v)

theorem simple_apply (v : U) (x : E) (f : Dual ℝ U) : simple v x f = f v • x := rfl

noncomputable def push (k : U →ₗ[ℝ] V) : Values U E →ₗ[ℝ] Values V E where
  toFun p := p.comp k.dualMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem push_apply (k : U →ₗ[ℝ] V) (p : Values U E) (f : Dual ℝ V) :
    push k p f = p (f.comp k) := rfl

theorem push_simple (k : U →ₗ[ℝ] V) (v : U) (x : E) :
    push k (simple v x) = simple (k v) x := by ext; rfl

theorem decompose [FiniteDimensional ℝ U] (p : Values U E) :
    ∑ i, simple (finBasis ℝ U i) (p ((finBasis ℝ U).coord i)) = p := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.sum_apply,simple_apply]
  simpa only [map_sum,map_smul] using congrArg p ((finBasis ℝ U).sum_dual_apply_smul_coord f)

theorem induction [FiniteDimensional ℝ U] (p : Values U E)
    {P : Values U E → Prop} (zero : P 0)
    (add : ∀ p q, P p → P q → P (p+q)) (pure : ∀ v x, P (simple v x)) : P p := by
  rw [← decompose p]
  exact Finset.sum_induction _ _ add zero (fun i _ => pure _ _)

end QINilpotent.PaperI.Mark

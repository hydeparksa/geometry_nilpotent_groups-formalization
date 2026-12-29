module

public import QINilpotent.PaperI.MarkCut.Second

/-! The ordinary first primitive is determined canonically on each cut. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {E L : Type u} {U V W Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
variable {G : Type*} [Group G] {S : Action G E} [CompleteSpace E]
    [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {P : ℕ → Space S}
variable {R : Coeff e U} {M : Space S} {p : Values U E} {η : L →ₗ[ℝ] Values U E}
    {π : U →ₗ[ℝ] V} {u z : Values V E} {α d : L →ₗ[ℝ] Values V E}

def Plain (e : ExpChart G L) (M : Space S) (α : L →ₗ[ℝ] Values V E) (z : Values V E) :=
  ∀ f, z f ∈ M.W ∧ ∀ a, S.HasD e a (z f) (M.P (α a f))

theorem Plain.unique {z' : Values V E} (h : Plain e M α z) (h' : Plain e M α z')
    (hm : Admissible e M) : z = z' :=
  LinearMap.ext fun f => Action.free_unique hm.free (h f).1 (h' f).1 _ (h f).2 (h' f).2

omit [IsTopologicalGroup G] in
theorem Plain.cut_eq (h : Plain e M α z) : cut M z = z := Mark.cut_eq (fun f => (h f).1)

theorem ordinary_first (hp : ∀ f, R.rows.Solves M η p f)
    (kill : ∀ a v, π (R.r a v) = 0)
    (hu : ∀ a f, S.HasD e a (u f) (d a f))
    (first : ∀ a, push π (η a) = α a + d a) :
    Plain e M α (push π p - cut M u) := by
  intro f
  refine ⟨M.W.sub_mem (hp _).1 (M.mem _),fun a => ?_⟩
  have he := ((hp (f.comp π)).2 a).sub ((hu a f).proj M)
  have hz : R.rows.s a (f.comp π) = 0 := by
    rw [R.row]
    ext v
    simp [kill]
  have ha : η a (f.comp π) = α a f + d a f := DFunLike.congr_fun (first a) f
  rw [Rows.target_apply,hz,map_zero,add_zero,ha,map_add,add_sub_cancel_right] at he
  exact he

theorem first_primitive (hm : Admissible e M) (hp : ∀ f, R.rows.Solves M η p f)
    (kill : ∀ a v, π (R.r a v) = 0)
    (hu : ∀ a f, S.HasD e a (u f) (d a f))
    (first : ∀ a, push π (η a) = α a + d a) (hz : Plain e M α z) :
    push π p = z + cut M u :=
  (sub_eq_iff_eq_add.mp ((ordinary_first hp kill hu first).unique hz hm))

end QINilpotent.PaperI.Mark

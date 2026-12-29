module

public import QINilpotent.PaperI.MarkPair.Natural

/-! Cutting scalar coefficients commutes with every linear map on values and transfers across a pairing. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology
open scoped RealInnerProductSpace

variable {E U V W Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
variable {G : Type*} [Group G] {S : Action G E} [CompleteSpace E]

noncomputable def cut (M : Space S) : Values U E →ₗ[ℝ] Values U E where
  toFun p := M.P.toLinearMap.comp p
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp

def Centred (S : Action G E) (p : Values U E) := ∀ f, p f ∈ (Space.fixed S ⊤).Wᗮ

theorem cut_apply (M : Space S) (p : Values U E) (f : Dual ℝ U) :
    cut M p f = M.P (p f) := rfl

theorem cut_push (M : Space S) (k : U →ₗ[ℝ] V) (p : Values U E) :
    cut M (push k p) = push k (cut M p) := rfl

theorem cut_eq {M : Space S} {p : Values U E} (h : ∀ f, p f ∈ M.W) : cut M p = p :=
  LinearMap.ext fun f => M.eq (h f)

theorem cut_cut (M : Space S) (p : Values U E) : cut M (cut M p) = cut M p :=
  cut_eq (fun _ => M.mem _)

variable [FiniteDimensional ℝ U] (β : U →ₗ[ℝ] U →ₗ[ℝ] W)

theorem cut_transfer (M : Space S) (p q : Values U E) :
    pair β p (cut M q) = pair β (cut M p) q := by
  simp only [pair_formula,cut_apply,M.symm]

theorem cut_remove {M : Space S} {p : Values U E} (h : cut M p = p) (q : Values U E) :
    pair β p (cut M q) = pair β p q := by rw [cut_transfer,h]

end QINilpotent.PaperI.Mark

module

public import QINilpotent.PaperI.TransportForms.Section

/-! The metric and its row operators. The row operator is the transpose of the operator in the manuscript, so its eigenvectors are the left eigenrows. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Representatives T E)
    {d : U} (h : Definite T d)

namespace Representatives

noncomputable def form (r : U) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  ((T.T.comp P.s).compl₂ P.s).compr₂ (Module.Dual.eval ℝ U r)

theorem form_apply (r : U) (x y : E) :
    P.form r x y = T.T (P.s x) (P.s y) r := rfl

theorem form_symm {s : U} (hs : s ∈ T.first) (x y : E) :
    P.form s x y = P.form s y x := passive_symm hs _ _

include h in
theorem form_pos {x : E} (hx : x ≠ 0) : 0 < P.form d x x :=
  h.2 _ (P.survives hx)

include h in
theorem form_injective : Function.Injective (P.form d) := by
  intro x y he
  by_contra hn
  have p := P.form_pos h (sub_ne_zero.mpr hn)
  rw [map_sub (P.form d),he,sub_self,LinearMap.zero_apply] at p
  exact lt_irrefl _ p

@[instance_reducible] noncomputable def core (h : Definite T d) : InnerProductSpace.Core ℝ E where
  inner := fun x y => P.form d x y
  conj_inner_symm x y := by simpa using P.form_symm h.1 y x
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · simp [hx]
    exact (P.form_pos h hx).le
  add_left x y z := by rw [map_add,LinearMap.add_apply]
  smul_left x y r := by simp
  definite x hx := of_not_not fun hn => (P.form_pos h hn).ne' hx

variable [FiniteDimensional ℝ E]

noncomputable def duality (h : Definite T d) : E ≃ₗ[ℝ] Dual ℝ E :=
  LinearEquiv.ofInjectiveOfFinrankEq (P.form d) (P.form_injective h) Subspace.dual_finrank_eq.symm

noncomputable def row (h : Definite T d) (r : U) : Module.End ℝ E :=
  (P.duality h).symm.toLinearMap.comp (P.form r)

theorem row_apply (r : U) (x y : E) :
    P.form d (P.row h r x) y = P.form r x y :=
  LinearMap.congr_fun ((P.duality h).apply_symm_apply (P.form r x)) y

theorem row_unit : P.row h d = 1 :=
  LinearMap.ext fun x => (P.duality h).symm_apply_apply x

theorem row_symm {s : U} (hs : s ∈ T.first) (x y : E) :
    P.form d (P.row h s x) y = P.form d x (P.row h s y) := by
  rw [P.form_symm h.1 x,P.row_apply,P.row_apply,P.form_symm hs]

end Representatives

end QINilpotent.PaperI.Transport

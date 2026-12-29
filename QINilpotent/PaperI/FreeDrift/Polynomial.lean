module

public import QINilpotent.PaperI.FreeDrift.Action
public import QINilpotent.Common.Polynomial.Regularity

/-! Polynomial variation on the generators implies polynomial variation
of the full linear map in exponential coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

namespace Model
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℕ} (F : Model V c)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M}
variable {n : ℕ} (C : CentralFiltration d n) (le : n ≤ c)
    {E : Type*} [AddCommGroup E] [Module ℝ E] {a : E → V →ₗ[ℝ] M}
    (p : ∀ v, PolynomialMap (fun x => a x v))

include p in
theorem polynomial_at (y : F.L) : PolynomialMap (fun x => F.linear C le (a x) y) := by
  let N : Submodule ℝ F.L := {
    carrier := {u | PolynomialMap (fun x => F.linear C le (a x) u)}
    zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero]; exact .const _
    add_mem' := by
      intro u v hu hv
      simp only [Set.mem_ofPred_eq,map_add]
      exact PolynomialMap.add hu hv
    smul_mem' := by
      intro r u hu
      simp only [Set.mem_ofPred_eq,map_smul]
      exact PolynomialMap.smul (.const r) hu }
  have first (v : V) : F.i v ∈ N := by
    change PolynomialMap (fun x => F.linear C le (a x) (F.i v))
    simp only [F.linear_lift]
    exact p v
  have full : N = ⊤ := by
    refine F.H.eq_top first ?_
    intro v u hu
    change PolynomialMap (fun x => F.linear C le (a x) (F.e.ad (F.i v) u))
    simp only [F.linear_ad,F.linear_lift]
    exact (p v).bilinear hu ((ContinuousLinearMap.coeLM ℝ).comp d.ad.toLinearMap)
  exact (show y ∈ N by rw [full]; exact Submodule.mem_top)

include p in
theorem polynomial_linear : PolynomialMap (fun x => F.linear C le (a x)) := by
  let b := finBasis ℝ F.L
  have h := PolynomialMap.pi (b := fun x j => F.linear C le (a x) (b j))
    (fun j => F.polynomial_at C le p (b j))
  have g := h.map ((LinearMap.toContinuousLinearMap.toLinearMap).comp (b.constr ℝ).toLinearMap)
  have eq (x : E) : b.constr ℝ (fun j => F.linear C le (a x) (b j)) =
      (F.linear C le (a x)).toLinearMap :=
    b.constr_self ℝ (F.linear C le (a x)).toLinearMap
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,eq] using! g

end Model

namespace Drift
variable {V ι T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype T] {c : ℕ} (D : Drift V ι T) (F : Model V c) (z : T → ℝ)

theorem polynomial : PolynomialMap (D.linear F) := by
  change PolynomialMap (fun w => F.linear F.H.central le_rfl (D.letters F w))
  refine F.polynomial_linear _ _ fun v => ?_
  simp only [D.letter]
  exact (.add (.const _) ((PolynomialMap.const _).smul (.linear (D.correction F))))

theorem continuous : Continuous (D.linear F) := (D.polynomial F).continuous

end Drift

end QINilpotent.PaperI.Geometry.Free

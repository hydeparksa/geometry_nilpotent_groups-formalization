module

public import QINilpotent.PaperI.ConeIdentification.Ray

/-! Rescaling a free word converges to its ordinary projection under the graded identification. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m}
    (Q : Split D)

attribute [local instance] gradedMetric graded_left
variable {P Q} (Φ : Identification P Q)
    {U : Submodule ℝ (Q.Layer 0)}
    {X W Z : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : ExpChart X W} {i : U →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    {S : Stratified a δ i n} (E : Extension S ((graded Q).stratified.leaf U) Z)
    {I : Type*} {l : Filter I} {t : I → ℝ} (ht : Tendsto t l (𝓝[>] 0))
    {ρ : X →* G} (hc : Continuous ρ)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (v.val : Q.Layer 0).val)

include ht hc mark
omit [IsIsometricSMul X X] in
theorem aligned (x : X) :
    Views P l t (fun j => ρ (δ.δ (t j)⁻¹ x)) (Φ.map.symm (E.π x).val.log) := by
  obtain ⟨w,rfl⟩ := words_onto S x
  induction w with
  | nil =>
    have eq : (E.π (wordPoint S [])).val.log = 0 := by rw [wordPoint,map_one]; rfl
    rw [eq,map_zero]
    simp only [wordPoint,map_one]
    exact views_one P l t
  | cons v w ih =>
    let y := e.exp.symm (ρ (S.horizontal.lift v))
    have h₁ : Views P l t (fun j => ρ (δ.δ (t j)⁻¹ (S.horizontal.lift v))) (P.pr 0 y) := by
      unfold Views
      refine (show Tendsto _ _ _ from views_ray P ht y).congr' ?_
      filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
      have hp := inv_pos.mpr (show 0 < t j from hj)
      rw [show δ.δ (t j)⁻¹ (S.horizontal.lift v) = a.exp (i ((t j)⁻¹ • v)) from S.scale hp v,
        map_smul i,a.map_line e ρ hc]
      rfl
    have hz : (E.π (S.horizontal.lift v)).val.log = Φ.map (P.pr 0 y) := by
      change (E.π (a.exp (i v))).val.log = _
      rw [E.graded.lift,show Φ.map (P.pr 0 y) = (v.val : Q.Layer 0).val from mark v]
      rfl
    have eq : Φ.map.symm (E.π (wordPoint S (v :: w))).val.log =
        P.prod 0 (Φ.map.symm (E.π (wordPoint S w)).val.log) (P.pr 0 y) := by
      rw [wordPoint,map_mul,Subgroup.coe_mul]
      change Φ.map.symm (Q.prod 0 _ (E.π (S.horizontal.lift v)).val.log) = _
      rw [hz,show ∀ x z, Φ.map.symm (Q.prod 0 x z) =
        P.prod 0 (Φ.map.symm x) (Φ.map.symm z) from Φ.symm.prod,Φ.map.symm_apply_apply]
    rw [eq]
    simpa only [wordPoint,map_mul] using Views.mul ht ih h₁

end QINilpotent.PaperI.Geometry

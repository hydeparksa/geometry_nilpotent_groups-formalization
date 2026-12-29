module

public import QINilpotent.PaperI.MovingTests.Projection

/-! The graded projection of the free lift commutes with the layer projections. Realise the second and third readings as fixed linear maps on the corresponding ordinary layers. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)
attribute [local instance] gradedMetric graded_left
variable {β : V →ₗ[ℝ] Q.Layer 0} {γ : X →* Q.Point}
    (hg : Flow.Graded Q.chart (Q.Layer 0).subtype a i γ β)
variable (q : W →ₗ[ℝ] M)
    (read : ∀ x ∈ stratum a i 2, q x = a.logHom Q.chart γ hg.cont x)

include S in
omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [IsIsometricSMul X X] in
theorem graded_stratum {k : ℕ} {x : W} (hx : x ∈ stratum a i k) :
    a.logHom Q.chart γ hg.cont x ∈ stratum Q.chart (Q.Layer 0).subtype k := by
  induction k generalizing x with
  | zero =>
    rw [stratum] at hx
    obtain ⟨v,rfl⟩ := hx
    rw [hg.log]
    exact mem_first_stratum _ _ _
  | succ k ih =>
    rw [stratum] at hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v,y,hy,rfl⟩ := h
      rw [ExpChart.logHom_ad S.smooth Q.smooth,hg.log]
      exact mem_next_stratum _ (ih hy)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
    | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [IsIsometricSMul X X] in
theorem graded_projection (k : ℕ) (x : W) :
    a.logHom Q.chart γ hg.cont (S.layer k x) = Q.pr k (a.logHom Q.chart γ hg.cont x) := by
  rw [← graded_layer]
  let T := (graded Q).stratified
  induction x using S.layer_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | mem j x hx =>
    by_cases h : j = k
    · subst k
      rw [S.layer_eq hx,T.layer_eq (graded_stratum Q S hg hx)]
    · rw [S.layer_zero h hx,T.layer_zero h (graded_stratum Q S hg hx),map_zero]

noncomputable def middle (β : V →ₗ[ℝ] Q.Layer 0) : M →ₗ[ℝ] M × (V →L[ℝ] M) where
  toFun x := (0,(Q.chart.ad.flip x).comp
    ((Q.Layer 0).subtype.comp β).toContinuousLinearMap)
  map_add' x y := by
    ext v
    · exact (zero_add _).symm
    · simp [map_add]
  map_smul' t x := by
    ext v
    · exact (smul_zero _).symm
    · simp [map_smul]

include read
omit [FiniteDimensional ℝ W] [IsIsometricSMul X X]

theorem middle_read (y : Q.Layer 0) (x : W) :
    secondRead S (0 : W →ₗ[ℝ] M) q (Q.Layer 0) (y,x) =
      middle Q β (Q.pr 1 (a.logHom Q.chart γ hg.cont x)) := by
  apply Prod.ext
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    change q (S.second x v) = Q.chart.ad (β v).val (Q.pr 1 (a.logHom Q.chart γ hg.cont x))
    rw [S.second_eval,read _ (mem_next_stratum _ (S.layer_mem 1 _)),
      ExpChart.logHom_ad S.smooth Q.smooth,hg.log,graded_projection Q S hg]
    rfl

omit [FiniteDimensional ℝ V] in
theorem top_read (y : Q.Layer 0) (x : W) :
    topRead S q (Q.Layer 0) (y,x) = Q.pr 2 (a.logHom Q.chart γ hg.cont x) :=
  (read _ (S.layer_mem 2 x)).trans (graded_projection Q S hg _ _)

end QINilpotent.PaperI.Moving

module

public import QINilpotent.PaperI.WordComparison.Path

/-! The joint second reading lies in the span of simultaneous brackets. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d} {S : Action A (Hilbert μ)}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}
    {u : G →* A} (hu : Continuous u)
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (p₀ : M →ₗ[ℝ] Y) (j : V →ₗ[ℝ] Y) (π : Y →ₗ[ℝ] V)
    {Z B : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup B] [Module ℝ B]
    (q₂ : L →ₗ[ℝ] B) (q₃ : L →ₗ[ℝ] Z)
variable (t : Triple V Z) (γ : V →ₗ[ℝ] V →ₗ[ℝ] B)
    (b₂ : ∀ x y, q₂ (e.ad (i x) (i y)) = γ x y)
    (b₃ : ∀ x y z, q₃ (H.tensor.T x y z) = t.T x y z)

open Submodule

noncomputable def pairSpace := map₂ (secondPair t γ) ⊤ ⊤

noncomputable def joint := (q₂.comp (H.layer 1)).prod (actionReader H q₃)

include b₂ b₃

omit [IsIsometricSMul G G] [FiniteDimensional ℝ L] in
theorem joint_bracket (x y : V) :
    joint H q₂ q₃ (e.ad (i x) (i y)) = secondPair t γ x y := by
  have eq := H.layer_eq (mem_next_stratum (e := e) x (mem_first_stratum e i y))
  refine Prod.ext ?_ (LinearMap.ext fun v => ?_)
  · change q₂ (H.layer 1 (e.ad (i x) (i y))) = γ x y
    rw [eq,b₂]
  · change q₃ (H.second (e.ad (i x) (i y)) v) = t.T v x y
    rw [H.second_eval,eq]
    exact b₃ v x y

omit [IsIsometricSMul G G] [FiniteDimensional ℝ L] in
theorem joint_mem (x : L) : joint H q₂ q₃ x ∈ pairSpace t γ := by
  have eq : joint H q₂ q₃ (H.layer 1 x) = joint H q₂ q₃ x := by
    refine Prod.ext ?_ (LinearMap.ext fun v => ?_)
    · exact congrArg q₂ (H.layer_eq (H.layer_mem 1 x))
    · change q₃ (H.second _ v) = q₃ (H.second _ v)
      rw [H.second_eval,H.second_eval,H.layer_eq (H.layer_mem 1 x)]
  rw [← eq]
  have sub : stratum e i 1 ≤ (pairSpace t γ).comap (joint H q₂ q₃) := by
    rw [stratum,stratum,span_le]
    rintro _ ⟨v,_,⟨w,rfl⟩,rfl⟩
    change joint H q₂ q₃ (e.ad (i v) (i w)) ∈ pairSpace t γ
    rw [joint_bracket H q₂ q₃ t γ b₂ b₃]
    exact apply_mem_map₂ _ mem_top mem_top
  exact sub (H.layer_mem 1 x)

end QINilpotent.PaperI.Geometry

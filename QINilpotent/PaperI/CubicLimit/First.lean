module

public import QINilpotent.PaperI.CubicLimit.Letters

/-! The cocycle identity propagates the first limit to each free group element. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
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
    {F : Cocycle μ A d}
    {u : G →* A} (hu : Continuous u)
variable (Y : Split P) (X : Split Q) (π : X.Layer 0 →ₗ[ℝ] V)
    {Φ : T → M} (s : F.Limit Y X Φ)
    (mark : ∀ v, π (X.project 0 (Φ (Y.pr 0 (a.exp.symm (u (H.horizontal.lift v)))))) = v)

include hu s mark

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem scaled_first (x : G) :
    MomentLimit μ atTop (scaledFirst Q X π F u D x) (H.horizontal.p x) := by
  obtain ⟨w,rfl⟩ := words_onto H x
  induction w with
  | nil =>
    rw [wordPoint,H.horizontal.one]
    apply (MomentLimit.const 0).congr
    refine Eventually.of_forall fun k => ?_
    filter_upwards [F.one] with ω h
    simp [scaledFirst,original,h]
  | cons v w ih =>
    rw [wordPoint,H.horizontal.add,show H.horizontal.p (H.horizontal.lift v) = v from H.horizontal.proj v]
    let σ := fun k => F.shift (u (D.δ (radius k) (wordPoint H w)))
    have t := (letter_limit H Q P hu Y X π s mark v).shift (σ := σ) (fun _ => F.mp _)
    apply (ih.add t).congr
    refine Eventually.of_forall fun k => ?_
    filter_upwards [F.rule (u (D.δ (radius k) (wordPoint H w)))
      (u (D.δ (radius k) (H.horizontal.lift v)))] with ω he
    simp only [scaledFirst,original,σ,map_mul,he,abelian_product Q (X.project 0) X.ordinary.kill,
      map_add,smul_add]

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem normal_first (x : G) :
    Tendsto (fun z : ℕ × Ω =>
        normalFirst D (dy z.1) (original F u (X.project 0) π z.2) x)
      (samples μ) (𝓝 (H.horizontal.p x)) := by
  simpa only [normalFirst,scaledFirst,dy,inv_inv] using
    (scaled_first H Q P hu Y X π s mark x).samples

end QINilpotent.PaperI.Geometry

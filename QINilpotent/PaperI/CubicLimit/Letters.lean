module

public import QINilpotent.PaperI.WeightedRay.Advance

/-! The projected original first map has the prescribed limit along every generator. -/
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

noncomputable def scaledFirst (F : Cocycle μ A d) (u : G →* A) (D : Dilations G)
    (x : G) (k : ℕ) (ω : Ω) : V :=
  dy k • original F u (X.project 0) π ω (D.δ (radius k) x)

include hu s mark

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem letter_limit (v : V) :
    MomentLimit μ atTop (scaledFirst Q X π F u D (H.horizontal.lift v)) v := by
  have t := (first_moments s (a.exp.symm (u (H.horizontal.lift v)))).linear π
  rw [mark] at t
  apply t.congr
  refine Eventually.of_forall fun k => Eventually.of_forall fun ω => ?_
  have eq : u (D.δ (radius k) (H.horizontal.lift v)) =
      a.exp (radius k • a.exp.symm (u (H.horizontal.lift v))) := by
    rw [show D.δ (radius k) (H.horizontal.lift v) = e.exp (i (radius k • v)) from
      H.scale (radius_pos k) v,map_smul i,e.map_line a u hu]
    rfl
  simp only [scaledFirst,original,eq,map_smul]

end QINilpotent.PaperI.Geometry

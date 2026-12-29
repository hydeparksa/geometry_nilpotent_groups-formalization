module

public import QINilpotent.PaperI.NetTests.Cover

/-! Pass to the original randomly shifted values only in estimating the moment of an individual test. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω A T Y : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {a : ExpChart A T}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} (P : CentralFiltration a n)
    {p : Ω → A → Y} [FiniteDimensional ℝ Y]
    {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {u : G →* A} (hu : Continuous u) (π : Y →ₗ[ℝ] V)
variable [IsTopologicalGroup G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ} (H : Stratified e D i c)
variable {R M : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Cocycle μ A d} {p₀ : M →ₗ[ℝ] Y} (kill : ∀ x y, p₀ (d.ad x y) = 0)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : List V → List V → Prop} (ℓ ℓ' : Y × L →ₗ[ℝ] E)
    {α γ : ℝ} (reg : UniformFirst a (ordinary F p₀))

noncomputable def initial (F : Cocycle μ A d) (u : G →* A) (p₀ : M →ₗ[ℝ] Y) (π : Y →ₗ[ℝ] V)
    (w : List V) (ω : Ω) : Y × L :=
  (p₀ (wordLog H F u w ω),e.exp.symm (travel H (original F u p₀ π ω) w))

include hu Q kill reg
omit [IsTopologicalGroup A] [FiniteDimensional ℝ T] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E]

theorem probe_ae (b : A) :
    ∀ᵐ ω ∂μ, ∀ w, probe H (ordinary F p₀) u π b w ω = initial H F u p₀ π w (F.shift b ω) := by
  filter_upwards [reg.moved_ae hu H Q kill b,reg.first_ae hu π H Q kill b] with ω hm hf w
  rw [probe,hm,hf]
  rfl

theorem test_growth (h : Growth μ WordTest.r (I := WordTest A W) α (fun z ω =>
      ℓ (initial H F u p₀ π z.w ω) - ℓ' (initial H F u p₀ π z.v ω))) :
    Growth μ WordTest.r α (testValue H (ordinary F p₀) u π ℓ ℓ' (W := W)) := by
  apply (h.shift (σ := fun z => F.shift z.b) (fun _ => F.mp _)).congr
  intro z
  filter_upwards [probe_ae hu π H Q kill reg z.b] with ω hw
  rw [testValue,hw,hw]

end QINilpotent.PaperI.Geometry

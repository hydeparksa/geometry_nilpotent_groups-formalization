module

public import QINilpotent.PaperI.MovingResult.Cone

/-! Paper I §18, th:moving. For uniform word quasi-isometries, pointwise convergence to a graded isomorphism suffices. The componentwise agreement criterion is moving_law. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

open Hull
universe u w
variable {G : Type*} {L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

variable {P Q} (Φ : Identification P Q)

variable {B : Set G} {E : Set H} {K : ℕ}
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G)) (r₀ : IsCompact E) (r₁ : E ∈ 𝓝 (1 : H))
    {R : ℕ → ℝ} {F : ℕ → G → H} (hr : Tendsto R atTop atTop)
    (qi : ∀ n, WordQI B E K (F n)) (lim : PointwiseLimit Φ R F)
    (FR : Estimates.Heat.Input.{0,w})

include b₀ b₁ r₀ r₁ hr qi lim FR

theorem th_moving : LiftsModulo Φ := by
  obtain ⟨T,U,hu,t,_⟩ := lim.hull hr b₀ b₁ r₀ r₁ qi
  obtain ⟨Ω,tΩ,co,sep,cnt,⟨π⟩⟩ := Family.model.{u,_,_,_,_} T
  let ω (j : ℕ) := π.symm ⟨U j,hu j⟩
  apply moving_cone Φ T π FR b₀ b₁ r₀ r₁ (ω := ω) hr
  simpa only [ω,π.apply_symm_apply] using t

theorem th_moving_full (zero : common P = ⊥) : Lifts Φ :=
  (th_moving Φ b₀ b₁ r₀ r₁ hr qi lim FR).full zero

end QINilpotent.PaperI.Moving

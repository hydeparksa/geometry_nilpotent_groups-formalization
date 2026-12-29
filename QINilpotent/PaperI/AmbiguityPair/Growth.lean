module

public import QINilpotent.PaperI.AmbiguityPair.Envelope

/-! Strict power estimates on two scalar rows give a common value on every system of cuts. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

open Threshold
universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {Y : L} {α β : L →ₗ[ℝ] Hilbert μ} {a b : ℝ}

theorem growth (h : RayPower e (fun g p => size p (Scalar.integral e S α g)) Y a) :
    ∃ c : ℝ, Threshold.Growth e S Y (α Y) (fun r => r ^ a) c := by
  obtain ⟨K,_,hk⟩ := h
  refine ⟨K 2,fun r hr t ht => ?_⟩
  have he := hk r hr t (by rw [abs_of_nonneg ht.1]; exact ht.2) 2 le_rfl (by simp)
  simp only [size_two,Scalar.line] at he
  exact he

theorem limit_of_powers [IsTopologicalGroup G] (strong : S.Strong)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b < 1)
    (u : RayPower e (fun g p => size p (Scalar.integral e S α g)) Y a)
    (v : RayPower e (fun g p => size p (Scalar.integral e S β g)) Y b)
    {P : ℕ → Space S} (cut : Common e P)
    (cen : β Y ∈ (Space.fixed S ⊤).Wᗮ)
    {p : ℕ → Hilbert μ} (d : ∀ j, S.HasD e Y (p j) ((P j).P (α Y))) :
    Tendsto (fun j => ⟪p j,β Y⟫) atTop (𝓝 (Threshold.limit e S Y (α Y) (β Y))) := by
  obtain ⟨_,hu⟩ := growth u
  obtain ⟨_,hv⟩ := growth v
  exact le_pairing strong (envelope ha (by linarith)) (envelope hb (by linarith))
    hu hv (summable sum) cut cen d

end QINilpotent.PaperI.Ambiguity

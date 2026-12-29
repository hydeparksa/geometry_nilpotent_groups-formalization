module

public import QINilpotent.PaperI.BoxObstruction.Rebase

/-! The divided displacements of the chosen crossings satisfy all the hypotheses for the variation on words. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise
open Variation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {ρ : ℝ}

variable [IsIsometricSMul G G]
namespace Record
variable {z : ∀ n : ℕ, Record f M U Q κ σ C n} {l : Ultrafilter ℕ} {u : G → V}
    {B : V ≃ₗ[ℝ] V} [Fintype ι]

noncomputable def Limits.motion (h : Limits z l u) (hl : (l : Filter ℕ) ≤ atTop)
    (q : Box f U Q) (hs : σ ≤ 1) (hk : κ ≤ 1/5)
    (hb : ∀ v, Tendsto (fun n => (z n).A v) (l : Filter ℕ) (𝓝 (clean f (B v)))) :
    Motion U l ((clean f).comp B.toLinearMap) u where
  ε n := (z n).ε
  A n := (z n).A
  F n := (z n).X
  g n := (z n).u
  pos n := (z n).epos
  small := (error_small z).mono_left hl
  columns := hb
  point := h
  lip n := (z n).X_lip
  base n := (z n).X_one
  expansion n x := by rw [Record.u,smul_inv_smul₀ (z n).epos.ne',add_sub_cancel]
  holder R := by
    obtain ⟨K,hK,k⟩ := q.holder z hs hk R
    exact ⟨K,hK,k.filter_mono hl⟩

def Passes (z : ∀ n : ℕ, Record f M U Q κ σ C n) (l : Ultrafilter ℕ) (p : L →ₗ[ℝ] Z) :=
  Tests U f p l (fun n => (z n).r) (fun n => (z n).t) (fun n => (z n).ε)
    (fun n => (z n).X)

end Record

end QINilpotent.PaperI.Geometry

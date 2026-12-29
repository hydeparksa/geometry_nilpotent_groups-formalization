module

public import QINilpotent.PaperI.BoxRecords.Gain

/-! Select the first crossing for a single height and sample. All earlier tests are then available at every admissible centre and radius. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}

structure Record (κ σ C : ℝ) (n : ℕ) where
  R : ℝ
  ω : Ω
  b : G
  r : ℝ
  m : ℕ
  w : G
  hc : 0 < C
  hs : 0 < σ
  large : (n:ℝ) ≤ R
  late : n < m
  good : M.good R ω
  range : BoxRange κ R (aspectAt m) r (dist 1 b)
  mem : w ∈ Q
  bad : bar C σ n * aspectAt m^(-σ) < ‖M.error f U ω b r (aspectAt m) w‖
  prior : ∀ j < m, SmallAt f M U Q κ σ (bar C σ n) R ω j

variable {f M U Q}

omit [FiniteDimensional ℝ V]

theorem FixedBound.record (h : FixedBound f M U Q d C) (hc : 0 < C)
    (hs : 0 < σ) (hd : σ ≤ d) (fail : ¬ BoxGain f M U Q κ σ) (n : ℕ) :
    Nonempty (Record f M U Q κ σ C n) := by
  classical
  have hb := hc.trans_le (bar_ge hc.le hs n)
  have no : ¬ (∀ᶠ R : ℝ in atTop, ∀ ω, M.good R ω → ∀ m,
      SmallAt f M U Q κ σ (bar C σ n) R ω m) := fun p => fail ⟨_,hb,p⟩
  have freq := not_eventually.mp no
  obtain ⟨R,hR,large,early⟩ := (freq.and_eventually ((eventually_ge_atTop (n:ℝ)).and
    (h.early hc.le hs hd κ n))).exists
  push Not at hR
  obtain ⟨ω,hω,m,hm⟩ := hR
  have ex : ∃ j, ¬ SmallAt f M U Q κ σ (bar C σ n) R ω j := ⟨m,hm⟩
  let j₀ := Nat.find ex
  have bad : ¬ SmallAt f M U Q κ σ (bar C σ n) R ω j₀ := Nat.find_spec ex
  have late : n < Nat.find ex := lt_of_not_ge fun hn => bad (early _ hn _ hω)
  unfold SmallAt at bad
  push Not at bad
  obtain ⟨b,r,range,w,hw,hbad⟩ := bad
  exact ⟨⟨R,ω,b,r,Nat.find ex,w,hc,hs,large,late,hω,range,hw,hbad,
    fun j hj => not_not.mp (Nat.find_min ex hj)⟩⟩

end QINilpotent.PaperI.Geometry

module

public import QINilpotent.PaperI.UpperTrial.Return

/-! The preliminary height improves the supported clock rows with a uniform gap. Returning at the lower height now contradicts feasibility or the excluded endpoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {P : Plan A τ κ Λ} {γ δ t b c : ℝ}
variable {r : Dual ℝ U → Axis ι κ Λ → ℝ}
variable {q d ε : ℝ}
variable (h : Initial P r γ) (m : Margin γ δ) (k : Range δ t) (w : Budget P r δ t)

theorem loss_exists (hδ : 0 < δ) (t b : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ 32*ε < δ ∧ (t < 1 → t+8*ε < 1) ∧ (b < t → b+ε < t) := by
  let u := if t < 1 then (1-t)/8 else 1
  let v := if b < t then t-b else 1
  have hu : 0 < u := by unfold u; split <;> linarith
  have hv : 0 < v := by unfold v; split <;> linarith
  obtain ⟨ε,a,e⟩ := exists_between (lt_min (show 0 < δ/32 by linarith) (lt_min hu hv))
  obtain ⟨f,g⟩ := lt_min_iff.mp e
  obtain ⟨j,l⟩ := lt_min_iff.mp g
  refine ⟨ε,a,by linarith,fun e => ?_,fun e => ?_⟩
  · simp [u,e] at j
    linarith
  simp [v,e] at l
  linarith

include h m in
theorem Initial.impossible (improve : Improves P r δ) : False := by
  obtain ⟨t,k,w,least⟩ := h.minimum m
  obtain ⟨ε,pos,small,drift,interior⟩ := loss_exists m.pos t (bottom P)
  have choose : ∃ q : ℚ, 0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ t ∧ t-ε/2 ≤ (q:ℝ) := by
    rcases w.nonneg.eq_or_lt with he|ht
    · exact ⟨0,by simp,by rw [Rat.cast_zero]; exact he.le,by rw [Rat.cast_zero]; linarith⟩
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt ht (show t-ε/2 < t by linarith))
    exact ⟨q,(max_lt_iff.mp hq).1.le,hq'.le,(max_lt_iff.mp hq).2.le⟩
  obtain ⟨q,h₀,h₁,h₂⟩ := choose
  have pre : Room P r δ t q (2+t+ε) ε :=
    ⟨h₀,h₁,by linarith [w.floor],by linarith,pos,small,drift,
      fun j hj => by linarith [w.support j hj]⟩
  have R₀ := improve q _ (pre.admissible k) (pre.trial h m k w)
  have sup (i : ι) (hi : A.p i P.y ≠ 0) : 4 * r (A.x i) .clock < t-ε := by
    linarith [R₀.mixed i hi,k.cap,m.pos]
  rcases w.floor.eq_or_lt with he|ht
  · have a : Room P r δ t q (2+t) ε :=
      ⟨h₀,h₁,by linarith,by linarith,pos,small,drift,fun i hi => by linarith [sup i hi]⟩
    have R := improve q _ (a.admissible k) (a.trial h m k w)
    linarith [R.endpoint]
  have lt := interior ht
  have a : Room P r δ t q (2+t-ε) ε :=
    ⟨h₀,h₁,by linarith,le_rfl,pos,small,drift,fun i hi => by linarith [sup i hi]⟩
  have R := improve q _ (a.admissible k) (a.trial h m k w)
  linarith [least _ (R.reduce h pos h₂ sup)]

end QINilpotent.PaperI.Upper

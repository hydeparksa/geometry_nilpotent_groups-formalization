module

public import QINilpotent.PaperI.UpperTrial.Room

/-! The two auxiliary readings on their own letters and all strict inequalities, including those used in the drift case. -/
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
variable (a : Room P r δ t q d ε)
include h m k a

theorem Room.long (i : κ) :
    topLen δ q * (1 + r (τ.flip (P.big i)) (.upper i)) < d := by
  obtain ⟨hb,ha,_⟩ := m.bounds (a.admissible k)
  have he := (h.gain _ (T.common_le_first (P.upper_mem i).1)).2 i
  have cmp := mul_le_mul_of_nonneg_left (add_le_add_right he (1:ℝ)) (hb.trans ha).le
  have lt : topLen δ q * (1 + γ) < d := by
    have H := mul_le_mul_of_nonneg_left (show γ ≤ 1 by linarith [m.gain,m.pos]) a.start
    unfold topLen
    nlinarith [m.room,a.below,a.small,a.height,m.pos,a.pos]
  exact cmp.trans_lt lt

theorem Room.brief (i : Λ) :
    botLen δ q * (1 + r (τ.flip (P.small i)) (.lower i)) < d := by
  have he := (h.raw (τ.flip (P.small i)) (.lower i)).2
  have cmp := mul_le_mul_of_nonneg_left (add_le_add_right he (1:ℝ)) (m.bounds (a.admissible k)).1.le
  refine cmp.trans_lt ?_
  unfold botLen
  linarith [a.below,a.small,a.height,m.pos]

noncomputable def Room.trial (h : Initial P r γ) (m : Margin γ δ) (k : Range δ t)
    (w : Budget P r δ t) (a : Room P r δ t q d ε) : Trial P r δ q d := by
  have e := a.pos
  have f := a.small
  have p := m.pos
  have s := m.small
  have cap := k.cap
  have b := k.base
  have ht := a.height
  have l := min_le_left (t+ε) (3/4:ℝ)
  have u := min_le_right (t+ε) (3/4:ℝ)
  refine ⟨min (t+ε) (3/4),t+ε,2+t-topLen δ t+ε,2+t-botLen δ t+ε,2-4*ε,
    m.limits (a.admissible k),a.floor,lt_min (by linarith) (by norm_num),l,?_,?_,?_,?_,
    fun i => a.below_bound h (w.passive i),fun i => a.below_bound h (w.upper i),
    fun i => a.below_bound h (w.lower i),fun i => a.hidden h m k (A.s_mem i),
    a.supported h m k,a.long h m k,a.brief h m k,?_,?_,?_,?_,?_,?_⟩
  · unfold topLen; linarith
  · unfold topLen botLen; linarith
  · unfold botLen; linarith
  · exact fun i j => lt_min (a.below_bound h (w.regular i) j)
      (by linarith [h.u m (a.admissible k) i j])
  · unfold topLen botLen; linarith
  · linarith
  · linarith
  · linarith
  · exact fun j ne => by linarith [a.short m k j ne]
  rcases lt_or_ge t 1 with lt|le
  · have g := a.drift lt
    have no : P.mixed = false := by
      by_contra! h'
      have fl := w.floor
      simp [bottom,show P.mixed = true by simpa using h'] at fl
      linarith
    exact .inr ⟨no,by linarith,by linarith⟩
  exact .inl (by linarith)

end QINilpotent.PaperI.Upper

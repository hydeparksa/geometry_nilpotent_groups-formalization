module

public import QINilpotent.Common.BCHThree
public import QINilpotent.PaperII.Shared.Grading

/-! Paper II §2. Carnot groups in exponential coordinates. The stratum
with index j has weight j+1. The integer c bounds the step from above.
The only dilation identity in the definition concerns the generators. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def stratum (e : ExpChart G L) (i : V →ₗ[ℝ] L) : ℕ → Submodule ℝ L
  | 0 => LinearMap.range i
  | j+1 => Submodule.span ℝ {z | ∃ v y, y ∈ stratum e i j ∧ e.ad (i v) y = z}

structure Stratified (e : ExpChart G L) (D : Dilations G) (i : V →ₗ[ℝ] L) (c : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ e.product
  injective : Function.Injective i
  scale : ∀ {r : ℝ}, 0 < r → ∀ v, D.δ r (e.exp (i v)) = e.exp (i (r • v))
  total : ⨆ j, stratum e i j = ⊤
  stop : stratum e i c = ⊥

variable {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}

theorem mem_first_stratum (e : ExpChart G L) (i : V →ₗ[ℝ] L) (v : V) :
    i v ∈ stratum e i 0 := by
  rw [stratum]
  exact ⟨v,rfl⟩

theorem mem_next_stratum (v : V) {j : ℕ} {y : L} (hy : y ∈ stratum e i j) :
    e.ad (i v) y ∈ stratum e i (j+1) := by
  rw [stratum]
  exact Submodule.subset_span ⟨v,y,hy,rfl⟩

theorem stratum_le {p : Submodule ℝ L} (first : ∀ v, i v ∈ p)
    (step : ∀ v y, y ∈ p → e.ad (i v) y ∈ p) (j : ℕ) : stratum e i j ≤ p := by
  induction j with
  | zero =>
    rw [stratum]
    rintro _ ⟨v,rfl⟩
    exact first _
  | succ j ih =>
    rw [stratum]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,y,h,rfl⟩
    exact step v _ (ih h)

theorem ad_stratum (law : ContDiff ℝ ∞ e.product) {p q : ℕ} {x y : L} (hx : x ∈ stratum e i p) (hy : y ∈ stratum e i q) :
    e.ad x y ∈ stratum e i (p+q+1) := by
  induction p generalizing x y q with
  | zero =>
    rw [stratum] at hx
    obtain ⟨v,rfl⟩ := hx
    simpa only [zero_add] using mem_next_stratum v hy
  | succ p ih =>
    rw [stratum] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,b,hb,rfl⟩ := hx
      have eq := ExpChart.ad_leibniz law (i v) b y
      rw [eq_sub_iff_add_eq.mpr eq.symm]
      apply Submodule.sub_mem
      · rw [Nat.succ_add]
        exact mem_next_stratum v (ih hb hy)
      · rw [Nat.succ_add,← Nat.add_succ]
        exact ih hb (mem_next_stratum v hy)
    | zero => simp
    | add x z _ _ h g => rw [map_add,add_apply]; exact Submodule.add_mem _ h g
    | smul a x _ h => rw [map_smul,smul_apply]; exact Submodule.smul_mem _ _ h

namespace Stratified
variable (H : Stratified e D i c)

include H

theorem eq_top {p : Submodule ℝ L} (first : ∀ v, i v ∈ p)
    (step : ∀ v y, y ∈ p → e.ad (i v) y ∈ p) : p = ⊤ := by
  exact top_unique (H.total ▸ iSup_le (stratum_le first step) : ⊤ ≤ p)

theorem higher_zero {j : ℕ} (hj : c ≤ j) : stratum e i j = ⊥ := by
  induction hj with
  | refl => exact H.stop
  | step _ ih => simp [stratum,ih]

theorem layer_induction {motive : L → Prop} (x : L)
    (mem : ∀ j y, y ∈ stratum e i j → motive y)
    (zero : motive 0) (add : ∀ y z, motive y → motive z → motive (y+z)) : motive x := by
  have hx : x ∈ ⨆ j, stratum e i j := by rw [H.total]; exact Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := motive) hx mem zero add

theorem ad_mem {p q : ℕ} {x y : L} (hx : x ∈ stratum e i p) (hy : y ∈ stratum e i q) :
    e.ad x y ∈ stratum e i (p+q+1) := ad_stratum H.smooth hx hy

end Stratified
end QINilpotent.PaperII

module

public import QINilpotent.PaperI.LengthCost.Ray

/-! A small rescaling of each strictly cheaper letter still leaves a strict gain. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G] {D : Subgroup G} {w : G → ℝ≥0∞ → ℝ} (l : Length D w)
variable [TopologicalSpace G] [IsTopologicalGroup G] {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
    {U : Submodule ℝ L} (m : e.matches D U) {x y : L} {a b h q : ℝ}

noncomputable def factor (δ r : ℝ) : ℝ := (max 1 r)^δ

theorem factor_pos (δ r : ℝ) : 0 < factor δ r := by unfold factor; positivity

theorem factor_eq (δ : ℝ) {r : ℝ} (hr : 1 ≤ r) : factor δ r = r^δ := by
  rw [factor,max_eq_right hr]

include m l

omit [IsTopologicalGroup G] in
theorem Length.lines (hx : x ∈ U) (pw : RayPower e w x a)
    (hb : 0 ≤ b) (cheap : b*a < h) {t : ℝ → ℝ} (q : ℝ)
    (eq : ∀ r : ℝ, 1 ≤ r → t r = q * r^b) :
    Families.Lines e (l.shorter h) (fun r => t r • x) := by
  intro s
  refine ⟨fun _ _ => (m _).mpr (U.smul_mem _ (U.smul_mem _ hx)),?_⟩
  simp only [smul_smul]
  apply Cost.below _ cheap
  apply pw.cost hb |s*q|
  intro r hr
  rw [eq r hr,← mul_assoc,abs_mul,abs_of_pos (by positivity : 0 < r^b)]

omit [IsTopologicalGroup G] in
theorem Length.slack (hx : x ∈ U) (pw : RayPower e w x a)
    (hb : 0 ≤ b) (cheap : b*a < h) (q : ℝ) (j : ℕ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, Families.Lines e (l.shorter h)
      (fun r => factor δ r ^ j • (q * r^b) • x) := by
  have ht : Tendsto (fun δ : ℝ => (b+δ*j)*a) (𝓝[>] 0) (𝓝 (b*a)) := by
    have hcont : Continuous (fun δ : ℝ => (b+δ*j)*a) := by fun_prop
    simpa using (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  filter_upwards [ht.eventually (gt_mem_nhds cheap),self_mem_nhdsWithin] with δ hd hd'
  have hδ : 0 < δ := hd'
  simp only [smul_smul]
  refine l.lines m hx pw (by positivity : 0 ≤ b+δ*j) hd q ?_
  intro r hr
  have hi : 0 < r := by linarith
  rw [factor_eq _ hr,Real.rpow_add hi,Real.rpow_mul hi.le,Real.rpow_natCast]
  ring

omit [IsTopologicalGroup G] in
theorem Length.shorten (hx : x ∈ U) (pw : RayPower e w x 1)
    (hh : 0 < h) (q : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, Families.Lines e (l.shorter h)
      (fun r => (factor δ r)⁻¹ • (q * r^h) • x) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)] with δ hd he
  have hδ : 0 < δ := hd
  have hδ' : δ < h := he
  simp only [smul_smul]
  refine l.lines m hx pw (sub_nonneg.mpr hδ'.le) (by linarith) q ?_
  intro r hr
  rw [factor_eq _ hr,Real.rpow_sub (by linarith : 0 < r),div_eq_mul_inv]
  ring

end QINilpotent.PaperI.Scaling

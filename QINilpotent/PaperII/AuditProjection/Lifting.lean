module

public import QINilpotent.PaperII.AuditProjection.Leading

/-! Lift the span of weight n+2 brackets to the commutator subgroup, using the higher layers to absorb product errors. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open scoped commutatorElement

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c n : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L]
include H

variable {S : Subgroup G}

omit [FiniteDimensional ℝ L] in
theorem filtered_ideal (n : ℕ) : e.ideal (filtration e i n) := by
  intro x y hy
  exact filtration_antitone (Nat.le_succ n) (H.central.lower x hy)

theorem adjust (higher : ∀ z ∈ filtration e i n, e.exp z ∈ S)
    {g : G} {z : L} (hg : g ∈ S) (err : e.exp.symm g - z ∈ filtration e i n) :
    e.exp z ∈ S := by
  have a := higher _ ((H.central.relative_mem (filtered_ideal H n) z _).mpr err)
  rw [ExpChart.relative,e.exp.apply_symm_apply,e.exp.apply_symm_apply] at a
  simpa only [mul_inv_cancel_right,inv_inv] using S.inv_mem (S.mul_mem a (S.inv_mem hg))

theorem lift_sum (higher : ∀ z ∈ filtration e i (n+1), e.exp z ∈ S)
    {x y : L} (hx : x ∈ filtration e i n) (u : e.exp x ∈ S) (v : e.exp y ∈ S) :
    e.exp (x+y) ∈ S := by
  apply adjust H higher (S.mul_mem u v)
  have a := H.central.product_error (show x - 0 ∈ H.central.stage n by rwa [sub_zero])
    (show y - y ∈ H.central.stage n by simp)
  simpa only [Stratified.central,ExpChart.product,e.zero,one_mul,e.exp.symm_apply_apply,
    zero_add,sub_self,sub_zero] using a

theorem lift_layer (higher : ∀ z ∈ filtration e i (n+2), e.exp z ∈ S)
    (comm : ∀ x : L, ∀ y ∈ filtration e i n, ⁅e.exp x,e.exp y⁆ ∈ S)
    {z : L} (hz : z ∈ filtration e i (n+1)) : e.exp z ∈ S := by
  suffices all : ∀ x ∈ stratum e i (n+1), ∀ r : ℝ, e.exp (r • x) ∈ S by
    rw [filtration_split] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    exact lift_sum H higher (stratum_le_filtration le_rfl hx)
      (by simpa only [one_smul] using all x hx 1) (higher _ hy)
  intro x hx
  rw [stratum] at hx
  induction hx using Submodule.span_induction with
  | zero => intro r; rw [smul_zero,e.zero]; exact S.one_mem
  | add a b ha _ u v =>
    intro r
    rw [smul_add]
    have t : a ∈ stratum e i (n+1) := by rwa [stratum]
    exact lift_sum H higher ((filtration e i _).smul_mem _ (stratum_le_filtration le_rfl t))
      (u r) (v r)
  | smul a b _ u => intro r; rw [smul_smul]; exact u _
  | mem a ha =>
    obtain ⟨v,y,hy,rfl⟩ := ha
    intro r
    rw [← map_smul]
    have t := (filtration e i n).smul_mem r (stratum_le_filtration le_rfl hy)
    exact adjust H higher (comm _ _ t) (leading H _ t)

end QINilpotent.PaperII.Audit

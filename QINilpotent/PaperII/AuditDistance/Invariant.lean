module

public import QINilpotent.PaperII.AuditDistance.Probe

/-! Left translation and normalised dilation preserve the test family. The resulting separation is left invariant and homogeneous. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Layers
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {W : ℕ → Submodule ℝ L} {c : ℕ}
    (h : Layers e i W c) [FiniteDimensional ℝ L]

include h

omit [IsTopologicalGroup G] h [FiniteDimensional ℝ L] in
theorem self (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x : G) : separation e i x x = 0 := by
  apply le_antisymm _ (separation_nonneg _ _ _ _)
  exact separation_le le_rfl fun _ _ => by simp

theorem swap (x y : G) : separation e i x y = separation e i y x := by
  have b (x y : G) := separation_le (separation_nonneg e i y x)
    (x := x) (y := y) fun _ p => (abs_sub_comm _ _).trans_le (h.bound p y x)
  exact le_antisymm (b x y) (b y x)

theorem triangle (x y z : G) :
    separation e i x z ≤ separation e i x y + separation e i y z := by
  apply separation_le (add_nonneg (separation_nonneg _ _ _ _) (separation_nonneg _ _ _ _))
  exact fun f b => (abs_sub_le _ (f y) _).trans (add_le_add (h.bound b _ _) (h.bound b _ _))

theorem left (a x y : G) : separation e i (a*x) (a*y) = separation e i x y := by
  have b (a x y : G) : separation e i (a*x) (a*y) ≤ separation e i x y := by
    apply separation_le (separation_nonneg _ _ _ _)
    intro f p
    have d : Probe e i (fun g => f (a*g)) :=
      ⟨p.cont.comp (continuous_const.mul continuous_id),fun g v => by
        rw [← mul_assoc]; exact p.line _ _⟩
    exact h.bound d x y
  exact le_antisymm (b a x y) (by simpa using b a⁻¹ (a*x) (a*y))

theorem contract {r : ℝ} (p : 0 < r) (x y : G) :
    separation e i (h.dil r x) (h.dil r y) ≤ r * separation e i x y := by
  apply separation_le (mul_nonneg p.le (separation_nonneg _ _ _ _))
  intro f a
  let u (g : G) := r⁻¹ * f (h.dil r g)
  have d : Probe e i u := by
    refine ⟨continuous_const.mul (a.cont.comp (h.dil_cont _)),fun g v => ?_⟩
    unfold u
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,h.preserve,h.dil_hor]
    simpa only [norm_smul,Real.norm_of_nonneg p.le] using a.line (h.dil r g) (r • v)
  have q := h.bound d x y
  unfold u at q
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p] at q
  exact q

theorem scale {r : ℝ} (p : 0 < r) (x y : G) :
    separation e i (h.dil r x) (h.dil r y) = r * separation e i x y := by
  apply le_antisymm (h.contract p _ _)
  have a := h.contract (inv_pos.mpr p) (h.dil r x) (h.dil r y)
  rw [h.dil_mul,h.dil_mul,inv_mul_cancel₀ p.ne',h.dil_unit,h.dil_unit,le_inv_mul_iff₀ p] at a
  exact a

end QINilpotent.PaperII.Audit.Layers

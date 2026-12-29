module

public import QINilpotent.PaperI.MovingFibre.Bounded

/-! A single anisotropic substitution realises every relative word in a compact part of a fibre. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n) (b : Basis ι ℝ V) (j : ι)

noncomputable def expand (r t : ℝ) :=
  W.substitution.act ((r/t) • axis b j (t^n))

theorem expand_right {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (u : W.G) :
    expand W b j r t (W.D.δ t (retract W b j (t^n)⁻¹ u)) = W.D.δ r u := by
  let A := (r/t) • axis b j (t^n)
  have he : A.comp ((t • LinearMap.id).comp (axis b j (t^n)⁻¹)) = r • LinearMap.id := by
    ext x
    simp only [A,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,map_smul]
    rw [← LinearMap.comp_apply,axis_comp,mul_inv_cancel₀ (by positivity),axis_one,smul_smul,
      mul_comm t,div_mul_cancel₀ _ ht.ne',LinearMap.id_apply]
  have h := congrArg (fun B => W.substitution.act B u) he
  rw [W.substitution.comp,W.substitution.comp,W.substitution.scale ht,W.substitution.scale hr] at h
  exact h

theorem expand_steps [Fintype ι] {K : Set W.G} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ {r t : ℝ}, 0 < r → 1 ≤ t → ∀ y ∈ K,
      ∃ z ∈ Powers.steps W.e (fun k => W.i (b k)) ^ N,
        W.D.δ r (retract W b j 0 y) * expand W b j r t z = W.D.δ r y := by
  let g (y : W.G) := (retract W b j 0 y)⁻¹ * y
  have hc : Continuous g := (retract_cont W b j 0).inv.mul continuous_id
  obtain ⟨A,hA,h⟩ := contract_compact W b j (hK.image hc)
  obtain ⟨N,hN⟩ := Powers.steps_compact_box W.H b hA
  refine ⟨N,fun {r t} hr ht y hy => ?_⟩
  have hz : retract W b j 0 (g y) = 1 := by
    unfold g
    rw [map_mul,map_inv,retract_retract,zero_mul,inv_mul_cancel]
  refine ⟨_,hN (h t ht _ (mem_image_of_mem g hy) hz),?_⟩
  rw [expand_right W b j hr (zero_lt_one.trans_le ht),← map_mul]
  simp [g]

theorem expand_line (k : ι) (r t s : ℝ) :
    expand W b j r t (W.e.exp (s • W.i (b k))) =
      W.H.horizontal.lift (s • ((r/t) • axis b j (t^n) (b k))) := by
  rw [← map_smul W.i]
  change W.substitution.act _ (W.H.horizontal.lift _) = _
  rw [W.substitution.lift,map_smul,LinearMap.smul_apply]

end QINilpotent.PaperI.Moving

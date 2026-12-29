module

public import QINilpotent.PaperII.ShortTranslation.Left

/-! Descending over the grading, each transferred left translation on a vertical line is identified using the differential at the identity. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Energy
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0}

theorem vertical (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (lim : limitAt D B 1 id)
    (rigid : ∀ y, TwoBound H (transfer B y) → gradedAffine D (transfer B y))
    (v : L) (hv : v ∈ filtration e i 1) : inLie e (leftSet B) v := by
  have ci : IsClosed ((⊤ : Subgroup G) : Set G) := isClosed_univ
  refine H.grading.induction ci (left_closed hf) (fun _ _ _ _ => Subgroup.mem_top _) ?_
    (p := 1) le_rfl hv (fun _ => Subgroup.mem_top _)
  intro j hj a _ ha _ swap
  let b (t : ℝ) := e.exp (t • a)
  have line : Homogeneous D (j+1) b := H.grading.line ha
  have hvert (s : ℝ) : H.horizontal.p (b s) = 0 :=
    line.vertical (P := H.horizontal) (A := MonoidHom.id G) (Nat.succ_le_succ hj)
      continuous_id (fun _ _ _ => rfl) s
  have past (s : ℝ) (x z : G) : B (b s*x*(x*b s)⁻¹*z) = b s*x*(x*b s)⁻¹ * B z := by
    have h : B (swapFactor x⁻¹ (e.exp (-s • a)) * z) =
        swapFactor x⁻¹ (e.exp (-s • a)) * B z := swap (-s) x⁻¹ z
    simpa only [swapFactor,neg_smul,e.neg,mul_inv_rev,inv_inv,b] using h
  have step (s : ℝ) (x : G) : B (b s*x) = B (b s)*B x := by
    have h := transfer_two H hf (hvert s) (past s)
    obtain ⟨p,q⟩ := transfer_lip hf hi (b s)
    have o : B.symm 1 = 1 := B.injective (by rw [Equiv.apply_symm_apply,one])
    have tr := translation H p q h (rigid _ h) (B x)
    change B (b s*B.symm (B x)) = B (b s*B.symm 1) * B x at tr
    rwa [Equiv.symm_apply_apply,o,mul_one] at tr
  intro t x
  have line' : Homogeneous D (j+1) (fun s => b (s*t)) :=
    ⟨line.cont.comp (continuous_id.mul continuous_const),fun s u => by rw [add_mul,line.add],
      fun r hr s => by rw [line.scale r hr,mul_assoc]⟩
  have eq := line_identified H hf one lim line' (fun s u => by rw [add_mul,line.add,step])
  rw [one_mul] at eq
  change B (b t * x) = b t * B x
  rw [step,eq]

end QINilpotent.PaperII.Short

module

public import QINilpotent.PaperI.EstimateEnergy.TaylorJet

/-! The kernel obtained by smoothing a compressed test on the other
side. Taylor expansion in the small translated coordinate gives a power
for each cancelled moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) (A : GradedScale e)

private noncomputable def shiftArg (e : ExpChart G L) (p : L × L × L) : L :=
  e.product (-p.2.1,e.product (-p.2.2,p.1))

omit [FiniteDimensional ℝ L] in
include C in
private theorem shiftArg_smooth : ContDiff ℝ ∞ (shiftArg e) :=
  C.smooth.comp (contDiff_snd.fst.neg.prodMk
    (C.smooth.comp (contDiff_snd.snd.neg.prodMk contDiff_fst)))

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
private theorem scaled_jets (η : Kernel e) (l : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S : ℝ} (hS : 0 < S), 1 ≤ S → ∀ d : ℕ, ‖A.act S‖ ≤ S^d →
      ∀ j ≤ l, ∀ v, ‖iteratedFDeriv ℝ j (A.push (inv_pos.mpr hS) (asSchwartz η)) v‖ ≤
        B * S^(A.dim+d*l) := by
  obtain ⟨B,hB,b⟩ := exists_smallTest η l
  refine ⟨B,zero_le_one.trans hB,fun {S} hS hs d hd j hj v => ?_⟩
  have eq : ⇑(A.push (inv_pos.mpr hS) (asSchwartz η)) = fun x => S^A.dim • value η (A.act S x) :=
    funext fun _ => A.push_inv hS _ _
  rw [eq,jet_smul (g := fun x => value η (A.act S x))
    ((value_smooth η).comp (A.act S).contDiff),abs_of_pos (pow_pos hS _),
    pow_add,pow_mul,mul_left_comm B]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hS _).le
  apply (jet_linear (value_smooth η) (A.act S) v j).trans
  exact mul_le_mul (b j hj _) ((pow_le_pow_left₀ (norm_nonneg _) hd _).trans
    (pow_le_pow_right₀ (one_le_pow₀ hs) hj)) (by positivity) (zero_le_one.trans hB)

include C in
private theorem translated_jets (η : Kernel e) (l : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S : ℝ} (hS : 0 < S), 1 ≤ S → ∀ d : ℕ, ‖A.act S‖ ≤ S^d →
      ∀ j ≤ l, ∀ x ∈ closedBall (0 : L) 1, ∀ z ∈ closedBall (0 : L) 1,
      ∀ v ∈ closedBall (0 : L) 1,
      ‖iteratedFDeriv ℝ j (fun p : L × L =>
        A.push (inv_pos.mpr hS) (asSchwartz η) (shiftArg e (x,p))) (z,v)‖ ≤
        B * S^(A.dim+d*l) := by
  have cc := isCompact_closedBall (0 : L) 1
  obtain ⟨D,hD,hd⟩ := compact_jets (shiftArg_smooth C) (cc.prod (cc.prod cc)) l
  obtain ⟨B,hB,b⟩ := scaled_jets A η l
  refine ⟨l.factorial * B * D^l,by positivity,fun {S} hS hs d le j hj x hx z hz v hv => ?_⟩
  let g := A.push (inv_pos.mpr hS) (asSchwartz η)
  apply (slice_jet (g := g ∘ shiftArg e) (g.smooth'.comp (shiftArg_smooth C)) x (z,v) j).trans
  apply (norm_iteratedFDeriv_comp_le g.smooth' (shiftArg_smooth C) (by simp : (j : ℕ∞ω) ≤ ∞)
    (x,z,v) (fun i hi => b hS hs d le i (hi.trans hj) _) (D := D) ?_).trans
  · rw [mul_right_comm _ (D^l),mul_assoc (l.factorial : ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj)
      (by positivity)) (pow_le_pow_right₀ hD hj) (by positivity) (by positivity)
  · intro i hi h
    exact (hd i (h.trans hj) (x,z,v) ⟨hx,hz,hv⟩).trans (le_self_pow₀ hD (by omega))

variable [MeasurableSpace L] (ν : Measure L) [BorelSpace L] [IsFiniteMeasureOnCompacts ν]

/-- The averaged kernel at centre `x` before application to the distribution. -/
noncomputable def averaged (T : L →L[ℝ] L) (K : Kernel e) (g : L → ℝ) (x z : L) :=
  ∫ y, value K y * g (e.product (-z, e.product (-T y,x))) ∂ν

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [BorelSpace L] [IsFiniteMeasureOnCompacts ν] in
theorem averaged_eq (T : L →L[ℝ] L) {K : Kernel e} (supp : Supported (closedBall 0 1) K)
    (g : L → ℝ) (x : L) : averaged ν T K g x =
      fun z => ∫ y in closedBall 0 1, value K y • g (e.product (-z, e.product (-T y,x))) ∂ν := by
  funext z
  symm
  simp only [smul_eq_mul,averaged]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (fun h => hy (supp h)),zero_mul]

include C in
/-- Uniform derivative estimate for the averaged kernel. The input
moments yield a power of the contraction norm, and each derivative of
the smoothing kernel costs at most the largest dilation exponent. -/
theorem averaged_jets (η : Kernel e) (n b : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S : ℝ} (hS : 0 < S), 1 ≤ S → ∀ d : ℕ, ‖A.act S‖ ≤ S^d →
      ∀ T : L →L[ℝ] L, ‖T‖ ≤ 1 → ∀ K : Kernel e, Supported (closedBall 0 1) K →
      Cancels ν (n+1) K → SmallTest 0 1 K → ∀ x ∈ closedBall (0 : L) 1,
      ∀ j ≤ b, ∀ z ∈ closedBall (0 : L) 1,
      ‖iteratedFDeriv ℝ j (averaged ν T K (A.push (inv_pos.mpr hS) (asSchwartz η)) x) z‖ ≤
        B * S^(A.dim+d*(n+1+b)) * ‖T‖^(n+1) := by
  obtain ⟨B,hB,h⟩ := translated_jets C A η (n+1+b)
  refine ⟨B * ν.real (closedBall (0 : L) 1),mul_nonneg hB measureReal_nonneg,?_⟩
  intro S hS hs d hd T ht K hK hc hb x hx j hj z hz
  let g := A.push (inv_pos.mpr hS) (asSchwartz η)
  let F (p : L × L) := g (shiftArg e (x,p))
  have hf : ContDiff ℝ ∞ F :=
    g.smooth'.comp ((shiftArg_smooth C).comp (contDiff_const.prodMk contDiff_id))
  have cancel (p : L → ℂ) (hp : Poly (n+1) p) :
      (∫ y in closedBall 0 1, value K y • p y ∂ν) = 0 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans (hc p hp)
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hK h)),zero_smul]
  rw [averaged_eq ν T hK]
  apply (taylor_jet hf (value_smooth K) hb.bound cancel ht
    (by positivity : 0 ≤ B * S^(A.dim+d*(n+1+b))) z j
    (h hS hs d hd _ (Nat.add_le_add_left hj _) x hx z hz)).trans
  exact le_of_eq (by ring)

end QINilpotent.PaperI.Estimates.Heat.Energy

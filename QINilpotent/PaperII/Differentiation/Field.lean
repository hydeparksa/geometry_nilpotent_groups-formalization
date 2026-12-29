module

public import QINilpotent.PaperII.Differentiation.Pansu

/-! The full Pansu field. We use its unique value wherever the
rescalings converge to a continuous homomorphism, and zero elsewhere.
Grading is automatic for locally Lipschitz maps. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter Metric Topology Set NNReal

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {F : G → G} {A : G →* G} {x : G}

def pansuAt (D : Dilations G) (F : G → G) (x : G) : Prop :=
  ∃ A : G →* G, limitAt D F x A ∧ Continuous A

noncomputable def pansu (e : ExpChart G L) (D : Dilations G) (F : G → G) (x : G) :
    L →L[ℝ] L := by
  classical
  exact if h : pansuAt D F x then e.logHom e h.choose h.choose_spec.2 else 0

theorem limitAt.pansu_eq (h : limitAt D F x A) (ha : Continuous A) (e : ExpChart G L) :
    pansu e D F x = e.logHom e A ha := by
  have p : pansuAt D F x := ⟨A,h,ha⟩
  have eq : p.choose = A :=
    MonoidHom.ext fun y => tendsto_nhds_unique (p.choose_spec.1 y) (h y)
  rw [pansu,dite_eq_left p]
  ext y
  rw [e.logHom_apply,e.logHom_apply,eq]

theorem pansu_zero (e : ExpChart G L) (h : ¬ pansuAt D F x) : pansu e D F x = 0 := by
  rw [pansu,dite_eq_right h]

variable [IsIsometricSMul G G]

theorem limitAt.continuous (h : limitAt D F x A) (hf : LocallyLipschitz F) : Continuous A := by
  obtain ⟨_,l⟩ := h.tangent.exists_lip hf
  exact l.continuous

variable [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Stratified e D i c)
    [FiniteDimensional ℝ L]

include H in
theorem Stratified.pansu_graded (hf : LocallyLipschitz F) (x : G) {r : ℝ} (hr : 0 < r)
    (v : L) : pansu e D F x (D.linear e r v) = D.linear e r (pansu e D F x v) := by
  by_cases h : pansuAt D F x
  · obtain ⟨A,lim,ha⟩ := h
    obtain ⟨_,lip⟩ := lim.tangent.exists_lip hf
    obtain ⟨_,lift⟩ := H.hom_lift (A := A) lip
    rw [lim.pansu_eq ha]
    apply e.exp.injective
    rw [e.exp_logHom,D.linear_exp e hr,H.hom_graded lift r hr,D.linear_exp e hr,e.exp_logHom]
  · simp [pansu_zero e h]

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V]
    (μ : Measure G) [IsHaarMeasure μ]

include H in
theorem Stratified.ae_pansu (hf : LocallyLipschitz F) : ∀ᵐ x ∂μ, pansuAt D F x := by
  apply (H.ae_block_local μ hf).mono
  rintro x ⟨_,A,lim,_,_⟩
  exact ⟨A,lim,lim.continuous hf⟩

end QINilpotent.PaperII

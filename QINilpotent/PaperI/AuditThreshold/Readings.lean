module

public import QINilpotent.PaperI.AuditCuts.Theorem
public import QINilpotent.PaperI.ThresholdPhysical.Theorem

/-! The ordinary error and the integral formula for the second measurement on the unmodified stationary maps. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.RegularHull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Threshold Scaling
universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G H M : Type*} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (T : RegularHull μ e d)
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}
variable [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    {m : ℕ} (D : CentralFiltration d m)
    [FiniteDimensional ℝ L] [IsIsometricSMul G G] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (u : Subdivision G) (v : Subdivision H)
    (O : Ordinary d V W) {w : ℝ → ℝ}

noncomputable def ordinaryError (p : M →ₗ[ℝ] V) (g : G) (ω : Ω) : V :=
  p (T.log g ω) - T.firstMark p (e.exp.symm g)

def Growth (p : M →ₗ[ℝ] V) (w : ℝ → ℝ) :=
  ∃ K : ℝ, ∀ᶠ r in atTop, ∀ g, dist 1 g ≤ r → lpNorm (T.ordinaryError p g) 2 μ ≤ K * w r

omit [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    [IsIsometricSMul G G] [IsTopologicalGroup G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem Growth.global {p : M →ₗ[ℝ] V} (h : T.Growth p w) (hw : Envelope w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r → ∀ g, dist 1 g ≤ r →
      lpNorm (T.ordinaryError p g) 2 μ ≤ B * w r := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨a,ha⟩ := eventually_atTop.1 hK
  let R := max 1 a
  have hr : 1 ≤ R := le_max_left _ _
  have wr := hw.pos hr
  have one := hw.pos (le_refl 1)
  refine ⟨max |K| (|K| * w R / w 1),by positivity,fun r h₁ g hg => ?_⟩
  rcases le_total R r with lr|lr
  · exact (ha _ ((le_max_right _ _).trans lr) g hg).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self K).trans (le_max_left _ _)) (hw.pos h₁).le)
  refine (ha R (le_max_right _ _) g (hg.trans lr)).trans ?_
  have h₂ : w 1 ≤ w r := hw.mono (mem_Ici.mpr le_rfl) h₁ h₁
  refine (mul_le_mul_of_nonneg_right (le_abs_self K) wr.le).trans ?_
  exact ((div_le_iff₀ one).mp (le_max_right |K| (|K| * w R / w 1))).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

omit [IsIsometricSMul H H] [IsIsometricSMul G G] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ W] [IsTopologicalGroup G] in
theorem primitive_space {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
    (eq : ∀ a, (fun ω => T.jet ω a) =ᵐ[μ] rep (θ a))
    (M : ℕ → Space T.shift.koopman) (z : ℕ → Values V (Hilbert μ)) :
    T.Primitive (fun j => (M j).P) O.p z ↔
      ∀ j, Plain e (M j) ((initial e T.shift.koopman d θ).original O) (z j) := by
  constructor
  · intro h j f
    refine ⟨?_,fun a => ?_⟩
    · rw [← (h j f).1]
      exact (M j).mem _
    obtain ⟨v,hv,hd⟩ := (h j f).2 a
    rw [← Lp.ext (hv.trans ((T.discrepancy_real eq O a) f).symm)]
    exact hd
  · intro h j f
    exact ⟨(M j).eq (h j f).1,fun a => ⟨_,(T.discrepancy_real eq O a) f,(h j f).2 a⟩⟩

end QINilpotent.PaperI.Hull.RegularHull

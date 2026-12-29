module

public import QINilpotent.PaperI.EstimateEnergy.Seminorm

/-! Ordinary moment conditions imply cancellation after any two translations
and inversion. The loss of order is fixed before the compact set is chosen. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)

omit [FiniteDimensional ℝ L] in
/-- Multiplication by a polynomial family of linear components raises
degree by a uniformly bounded amount on all affine slices. -/
private theorem multiply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → L} (hf : PolynomialMap f) :
    ∃ d : ℕ, ∀ (T : L →ₗ[ℝ] E) (a : E) (l : L →ₗ[ℝ] ℝ)
      {n : ℕ} {p : L → ℂ}, Poly n p →
        Poly (n+d) (fun x => l (f (T x + a)) • p x) := by
  induction hf with
  | const v => exact ⟨0,fun _ _ l _ _ hp => hp.smul (l v)⟩
  | add _ _ h k =>
    obtain ⟨d,h⟩ := h
    obtain ⟨b,k⟩ := k
    refine ⟨max d b,fun T a l _ _ hp => ?_⟩
    simp only [map_add,add_smul]
    exact .add ((h T a l hp).mono (by omega)) ((k T a l hp).mono (by omega))
  | factor u _ h =>
    obtain ⟨d,h⟩ := h
    refine ⟨d+1,fun T a l _ _ hp => ?_⟩
    simp only [map_smul,map_add,add_smul,smul_assoc,← Nat.add_assoc]
    exact .add (.mul (u.comp T) (h T a l hp)) (((h T a l hp).smul (u a)).weaken)

include C in
theorem centred_order (m : ℕ) :
    ∃ b : ℕ, ∀ (u v : L) (inv : Bool) (p : L → ℂ), Poly m p →
      Poly b (fun x => p (e.product (e.product (u,if inv then -x else x),v))) := by
  let f (z : (L × L) × L) := e.product (e.product z.1,z.2)
  have hf : PolynomialMap f := (Integration.product C).comp
    (((Integration.product C).comp (PolynomialMap.linear (LinearMap.fst ℝ (L × L) L))).pair
      (PolynomialMap.linear (LinearMap.snd ℝ (L × L) L)))
  obtain ⟨d,h⟩ := multiply hf
  refine ⟨m*(d+1),fun u v inv p hp => ?_⟩
  let s : L →ₗ[ℝ] L := if inv then -LinearMap.id else LinearMap.id
  let T : L →ₗ[ℝ] (L × L) × L := ((0 : L →ₗ[ℝ] L).prod s).prod 0
  let a := ((u,(0:L)),v)
  have eq (x : L) : e.product (e.product (u,if inv then -x else x),v) = f (T x + a) := by
    cases inv <;> simp [f,T,s,a]
  simp_rw [eq]
  induction hp with
  | zero => exact .zero _
  | const n z => rw [Nat.succ_mul, Nat.add_succ]; exact .const _ _
  | add _ _ h k => exact .add h k
  | mul l _ k =>
    rw [Nat.succ_mul]
    exact (h T a l k).mono (by omega)

variable [MeasurableSpace L] (ν : Measure L)

include C in
theorem of_moments (m : ℕ) :
    ∃ b : ℕ, ∀ φ : Kernel e, Cancels ν b φ → Centred ν m φ := by
  obtain ⟨b,h⟩ := centred_order C m
  exact ⟨b,fun _ hc u v inv p hp => hc _ (h u v inv p hp)⟩

end QINilpotent.PaperI.Estimates.Heat.Energy

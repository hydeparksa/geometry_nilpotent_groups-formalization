module

public import QINilpotent.PaperII.Shared.Cosets

/-! The normaliser tower terminates by triangularity. This gives a way to
integrate curves tangent to a closed subgroup without assuming it normal. -/
@[expose] public section
namespace QINilpotent.PaperII
open Metric Subgroup
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]

theorem normaliser_closed {H : Subgroup G} (hc : IsClosed (H : Set G)) :
    IsClosed (normalizer (H : Set G) : Set G) := by
  let A := {g : G | ∀ h : H, g * h.val * g⁻¹ ∈ H}
  have c : IsClosed A := by
    unfold A
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun h => hc.preimage (show Continuous (fun g : G => g * h.val * g⁻¹)
      from (continuous_id.mul continuous_const).mul continuous_inv)
  suffices (normalizer (H : Set G) : Set G) = A ∩ (fun g : G => g⁻¹) ⁻¹' A by
    rw [this]
    exact c.inter (c.preimage continuous_inv)
  ext g
  constructor
  · intro hg
    exact ⟨fun h => (mem_normalizer_iff.mp hg h).mp h.property,
      fun h => (mem_normalizer_iff.mp ((normalizer (H : Set G)).inv_mem hg) h).mp h.property⟩
  · rintro ⟨h₁,h₂⟩
    refine mem_normalizer_iff.mpr fun x => ⟨fun hx => h₁ ⟨x,hx⟩, fun hx => ?_⟩
    have mem : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ ∈ H := h₂ ⟨_,hx⟩
    simpa [mul_assoc] using mem

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (T : Triangular e) [IsIsometricSMul G G]

/-- Every conjugate of the corresponding layer lies in the subgroup. -/
def containsStage (p : ℕ) (H : Subgroup G) : Prop :=
  ∀ a ∈ T.stage p, ∀ b : G, b * e.exp a * b⁻¹ ∈ H

theorem normaliser_step {p : ℕ} {H : Subgroup G} (hc : IsClosed (H : Set G))
    (h : containsStage T (p+1) H) : containsStage T p (normalizer (H : Set G)) := by
  intro a ha b
  refine mem_normalizer_iff.mpr fun x => ?_
  obtain ⟨y,hy⟩ := e.exp.surjective (b⁻¹ * x * b)
  let d (g : G) := infDist g (H : Set G)
  have diff := (T.raise ha (show y ∈ T.stage 0 by rw [T.start]; exact Submodule.mem_top)).1
  have inv : invisible e d (T.ad a y - y) := by
    intro r u v
    have m := h _ ((T.stage (p+1)).smul_mem r diff) u
    simpa [mul_assoc, d] using infDist_left m (u*v)
  have eq := discard_vector e (f := d) (lipschitz_infDist_pt _).continuous y _ inv b b⁻¹
  rw [add_sub_cancel, ← T.conj, hy] at eq
  have id₁ : b * (e.exp a * (b⁻¹ * x * b) * (e.exp a)⁻¹) * b⁻¹ =
      b * e.exp a * b⁻¹ * x * (b * e.exp a * b⁻¹)⁻¹ := by group
  have id₂ : b * (b⁻¹ * x * b) * b⁻¹ = x := by group
  rw [id₁, id₂] at eq
  change x ∈ (H : Set G) ↔ _ ∈ (H : Set G)
  rw [hc.mem_iff_infDist_zero ⟨1,H.one_mem⟩, hc.mem_iff_infDist_zero ⟨1,H.one_mem⟩]
  exact iff_of_eq (congrArg (· = 0) eq).symm

include T in
theorem normaliser_induction {P : Subgroup G → Prop} (top : P ⊤)
    (step : ∀ H : Subgroup G, IsClosed (H : Set G) → P (normalizer (H : Set G)) → P H)
    (H : Subgroup G) (hc : IsClosed (H : Set G)) : P H := by
  have aux (p : ℕ) : ∀ K : Subgroup G, IsClosed (K : Set G) → containsStage T p K → P K := by
    induction p with
    | zero =>
      intro K _ hk
      suffices K = ⊤ by rwa [this]
      apply top_unique
      intro g _
      obtain ⟨y,rfl⟩ := e.exp.surjective g
      simpa using hk y (by rw [T.start]; exact Submodule.mem_top) 1
    | succ p ih =>
      intro K ck hk
      exact step K ck (ih _ (normaliser_closed ck) (normaliser_step T ck hk))
  apply aux T.depth H hc
  intro a ha b
  rw [T.stop] at ha
  have hz : a = 0 := ha
  simp [hz, e.zero]

end QINilpotent.PaperII

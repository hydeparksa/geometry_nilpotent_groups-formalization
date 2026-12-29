module

public import QINilpotent.PaperI.HullClosure.Topology
public import QINilpotent.PaperI.HullPatch.Approximation

/-! The pointwise closure is compact. A spare target step retains the lower bound. Coarse surjectivity follows by taking preimages in a fixed compact source ball. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {B : Set G} {R : Set H} {K : ℕ} (e : ExpChart G L) (d : ExpChart H M)
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1:G)) (r₀ : IsCompact R) (r₁ : R ∈ 𝓝 (1:H))
    {E : Set (G → H)} (qi : ∀ f ∈ E, WordQI B R K f)

include qi e d b₁ r₀ in
omit [IsTopologicalGroup G] in
theorem compact_closure : IsCompact (closure E) := by
  let _ := d.exp.t2Space
  choose n hn using fun x : G => compact_word e b₁ (isCompact_singleton (x := x))
  apply (isCompact_pi_infinite fun x => Window.compact_power r₀ (K*(n x+1))).closure_of_subset
  intro f hf x
  have h := (qi _ hf).upper 1 x (n x) (by rw [inv_one,one_mul]; exact hn _ rfl)
  rwa [(qi _ hf).based,inv_one,one_mul] at h

include qi e d b₀ b₁ r₀ r₁

theorem onto_closure
    (cont : Continuous (fun z : closure E × G => z.1.val z.2)) (y : H) :
    ∀ f ∈ closure E, ∃ x, y⁻¹ * f x ∈ R^K := by
  let _ := d.exp.t2Space
  obtain ⟨n,hn⟩ := compact_word d r₁ (isCompact_singleton (x := y))
  let T := B^(K*(n+K+1))
  let U := {z : closure E × G | z.2 ∈ T ∧ y⁻¹ * z.1.val z.2 ∈ R^K}
  have hw : IsCompact T := Window.compact_power b₀ _
  have he : IsClosed {z : closure E × G | y⁻¹ * z.1.val z.2 ∈ R^K} :=
    (Window.compact_power r₀ K).isClosed.preimage (continuous_const.mul cont)
  let _ := isCompact_iff_compactSpace.mp (compact_closure e d b₁ r₀ qi)
  have hc : IsCompact U := by
    simpa only [U,Set.ofPred_and,Set.univ_prod] using! (isCompact_univ.prod hw).inter_right he
  let p := fun z : closure E × G => z.1.val
  have incl : E ⊆ p '' U := by
    intro f hf
    obtain ⟨x,hx⟩ := (qi f hf).onto y
    have hg := compose_words (a := 1) (b := y) (by rw [inv_one,one_mul]; exact hn rfl) hx
    rw [inv_one,one_mul] at hg
    exact ⟨(⟨f,subset_closure hf⟩,x),⟨(qi f hf).lower_one _ _ hg,hx⟩,rfl⟩
  intro f hf
  obtain ⟨z,hz,rfl⟩ := closure_minimal incl
    (hc.image (continuous_subtypeVal.comp continuous_fst)).isClosed hf
  exact ⟨z.2,hz.2⟩

theorem qi_closure
    (cont : Continuous (fun z : closure E × G => z.1.val z.2)) :
    ∀ f ∈ closure E, WordQI B R (K*2) f := by
  let _ := d.exp.t2Space
  have hd (x y : G) : Continuous (fun f : G → H => (f x)⁻¹ * f y) :=
    (continuous_apply _).inv.mul (continuous_apply _)
  have hr := mem_of_mem_nhds r₁
  intro f hf
  constructor
  · exact closure_minimal (s := E) (fun _ hg => (qi _ hg).based)
      (isClosed_eq (continuous_apply 1) continuous_const) hf
  · intro x y n hxy
    refine Set.pow_subset_pow_right hr (Nat.mul_le_mul_right _ (show K ≤ K*2 by omega)) ?_
    exact closure_minimal (s := E) (fun _ hg => (qi _ hg).upper x y n hxy)
      ((Window.compact_power r₀ _).isClosed.preimage (hd x y)) hf
  · intro x y n hxy
    have hv : R^(n+1) ∈ 𝓝 ((f x)⁻¹*f y) := by
      let z := (f x)⁻¹*f y
      have hh := (continuous_const.mul continuous_id' :
        Continuous fun w => z⁻¹*w).tendsto z
      simp only [Pi.mul_apply,inv_mul_cancel] at hh
      rw [pow_succ]
      filter_upwards [hh.eventually r₁] with w hw
      simpa only [z,mul_inv_cancel_left] using Set.mul_mem_mul hxy (show z⁻¹*w ∈ R from hw)
    obtain ⟨g,hg,hg'⟩ := mem_closure_iff_nhds.mp hf _ ((hd x y).continuousAt.preimage_mem_nhds hv)
    have le : K*(n+1+1) ≤ K*2*(n+1) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Set.pow_subset_pow_right (mem_of_mem_nhds b₁) le ((qi _ hg').lower _ _ _ hg)
  · intro y
    obtain ⟨x,hx⟩ := onto_closure e d b₀ b₁ r₀ r₁ qi cont y f hf
    exact ⟨x,Set.pow_subset_pow_right hr (by omega) hx⟩

end QINilpotent.PaperI.Hull

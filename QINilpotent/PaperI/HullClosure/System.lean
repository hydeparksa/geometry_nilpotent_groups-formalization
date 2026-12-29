module

public import QINilpotent.PaperI.HullClosure.Word

/-! The compact family consists of limits of rebased smoothings, with a single set of word constants and a common system of local charts. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

open Geometry

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Set G} {R : Set H} {K : ℕ} (law : smoothLaw e) (out : smoothLaw d)
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1:G)) (r₀ : IsCompact R) (r₁ : R ∈ 𝓝 (1:H))

structure Family (e : ExpChart G L) (d : ExpChart H M) (B : Set G) (R : Set H) where
  law : smoothLaw e
  out : smoothLaw d
  carrier : Set (G → H)
  compact : IsCompact carrier
  atlas : Atlas L M
  fits : ∀ f ∈ carrier, atlas.Fits e d f
  constant : ℕ
  qi : ∀ f ∈ carrier, WordQI B R constant f
  shift : ∀ f ∈ carrier, ∀ x, rebased f x ∈ carrier

omit [IsTopologicalGroup G] [TopologicalSpace G] in
theorem rebases {E : Set (G → H)} (h : ∀ f ∈ E, ∀ x, rebased f x ∈ E) :
    ∀ f ∈ closure E, ∀ x, rebased f x ∈ closure E := by
  intro f hf x
  have hc : Continuous (fun u : G → H => rebased u x) := continuous_pi fun y =>
    (continuous_apply _).inv.mul (continuous_apply _)
  exact closure_minimal (s := E) (t := (fun u => rebased u x) ⁻¹' closure E)
    (fun u hu => subset_closure (h u hu x))
    (isClosed_closure.preimage hc) hf

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [TopologicalSpace G] [TopologicalSpace H] in
theorem rebase_twice (f : G → H) (x y : G) : rebased (rebased f x) y = rebased f (x*y) := by
  ext z
  simp [rebased,mul_assoc]

include law out b₀ b₁ r₀ r₁ in
theorem regular_family {ι : Type*} (F : ι → G → H) (h : ∀ i, WordQI B R K (F i)) :
    ∃ (T : Family e d B R) (J : ℕ) (u : ι → G → H),
      (∀ i x, (F i x)⁻¹ * u i x ∈ R^J ∧ (u i x)⁻¹ * F i x ∈ R^J) ∧
      T.carrier = closure {f | ∃ i x, f = rebased (u i) x} := by
  obtain ⟨A,J,σ,hσ⟩ := approximate law out b₁ r₀ r₁ K
  let u := fun i => σ (F i)
  let E := {f | ∃ i x, f = rebased (u i) x}
  have hw : ∀ f ∈ E, WordQI B R (enlarged K J) f := by
    rintro _ ⟨i,x,rfl⟩
    exact ((hσ _ (h i)).2 x).2
  have ha : E ⊆ {f | A.Fits e d f} := by
    rintro _ ⟨i,x,rfl⟩
    exact ((hσ _ (h i)).2 x).1
  have fits : ∀ f ∈ closure E, A.Fits e d f := fun _ hf =>
    closure_minimal ha (A.fits_closed law out) hf
  have shift : ∀ f ∈ E, ∀ x, rebased f x ∈ E := by
    rintro _ ⟨i,x,rfl⟩ y
    exact ⟨i,x*y,rebase_twice _ _ _⟩
  have w := qi_closure e d b₀ b₁ r₀ r₁ hw (joint law out fits)
  exact ⟨⟨law,out,closure E,compact_closure e d b₁ r₀ hw,A,fits,_,w,rebases shift⟩,
    J,u,fun i => (hσ _ (h i)).1,rfl⟩

end QINilpotent.PaperI.Hull

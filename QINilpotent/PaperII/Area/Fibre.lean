module

public import QINilpotent.PaperII.Area.Weight

/-! The value on a fibre is the sum over precisely those patches
whose images contain the target point. The series notation is
convenient on exceptional fibres and agrees with a finite sum on
almost every fibre. -/
@[expose] public section
namespace QINilpotent.PaperII.Area
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing

variable {G : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {F : G → G} {r b : G → ℝ} {K A U W : Set G} {y x : G} {M : ℝ}
variable {ι : Type*} [Nonempty G] {K : ι → Set G}
    (q : ∀ i, Patch μ F r (K i))

def preimages (F : G → G) (A : Set G) (y : G) := A ∩ F ⁻¹' {y}

noncomputable def total {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (F : G → G) (A : Set G) (b : G → E) (y : G) :=
  ∑' x : preimages F A y, b x.val

noncomputable def count (F : G → G) (r : G → ℝ) (A : Set G) :=
  total F A (sign ∘ r)

omit [BorelSpace G] in
theorem on_fibre (sub : ∀ i, K i ⊆ A) (ds : Pairwise (Function.onFun Disjoint K))
    (h : ∀ x ∈ A, F x = y → ∃ j, x ∈ K j) (b : G → ℝ) :
    total F A (fun x => b x * sign (r x)) y = ∑' i, (q i).weight b y := by
  let S := {i | y ∈ F '' K i}
  let Z := preimages F A y
  let g (i : S) : Z := ⟨Function.invFunOn F (K i.val) y,
    sub _ (Function.invFunOn_mem i.property),Function.invFunOn_eq i.property⟩
  have p (i : S) : (g i).val ∈ K i.val := Function.invFunOn_mem i.property
  have inj : Function.Injective g := by
    intro i j e
    exact Subtype.ext (by_contra fun n => Set.disjoint_left.mp (ds n) (p i) (e.symm ▸ p j))
  have sur : Function.Surjective g := by
    rintro ⟨x,m,e⟩
    obtain ⟨i,a⟩ := h x m e
    let j : S := ⟨i,⟨x,a,e⟩⟩
    exact ⟨j,Subtype.ext ((q i).inj (p j) a ((Function.invFunOn_eq j.property).trans
      (show F x = y from e).symm))⟩
  let f (z : Z) := b z.val * sign (r z.val)
  have e := (Equiv.ofBijective g ⟨inj,sur⟩).tsum_eq f
  refine e.symm.trans ?_
  have z : (fun i => (q i).weight b y) = S.indicator (fun i => (q i).weight b y) := by
    funext i
    by_cases m : i ∈ S
    · rw [indicator_of_mem m]
    rw [indicator_of_notMem m,Patch.weight,indicator_of_notMem (show y ∉ F '' K i from m)]
  rw [z,← tsum_subtype]
  refine tsum_congr fun i => ?_
  have t := (q i.val).at_image (p i) b
  rw [show F (g i).val = y from (g i).property.2] at t
  exact t.symm

end QINilpotent.PaperII.Area

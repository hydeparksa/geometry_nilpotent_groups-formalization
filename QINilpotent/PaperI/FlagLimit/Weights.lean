module

public import QINilpotent.PaperI.FlagLimit.Frame

/-! The rational weights and their upper and exact inequalities in the chosen frame. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Frame
variable (f : Frame t ι)

noncomputable def w (i : ι) : ℚ := (1 + f.q i) / 2

noncomputable def layer (r : ℚ) : Submodule ℝ V := Submodule.span ℝ (f.e '' {i | f.w i = r})

noncomputable def high (r : ℚ) : Submodule ℝ V := Submodule.span ℝ (f.e '' {i | r ≤ f.w i})

theorem bounds (i : ι) : f.w i ∈ Icc (1/2 : ℚ) 1 := by
  have a : 0 ≤ f.q i := by exact_mod_cast (f.pattern.bound i).1
  have b : f.q i ≤ 1 := by exact_mod_cast (f.pattern.bound i).2
  unfold w
  exact ⟨by linarith, by linarith⟩

theorem weight_mono {i j : ι} (h : f.d.b.val (f.e i) ≤ f.d.b.val (f.e j)) :
    f.w i ≤ f.w j := by
  have a : f.q i ≤ f.q j := by exact_mod_cast f.pattern.order i j h
  unfold w
  linarith

theorem full {i : ι} (h : f.d.b.val (f.e i) = 1) : f.w i = 1 := by
  have a : f.q i = 1 := by exact_mod_cast f.pattern.one i h
  norm_num [w,a]

theorem upper {i j k : ι} (n : t.T (f.e i) (f.e j) (f.e k) ≠ 0) :
    f.w i + f.w j + f.w k ≤ 2 := by
  have h : f.q i + f.q j + f.q k ≤ 1 := by
    exact_mod_cast f.pattern.upper i j k (f.d.upper n)
  unfold w
  linarith

theorem keep {i j k : ι} (h : f.d.b.val (f.e i) +
    f.θ * (f.d.b.val (f.e j) + f.d.b.val (f.e k)) = 1) :
    f.w i + f.w j + f.w k = 2 := by
  have a : f.q i + f.q j + f.q k = 1 := by exact_mod_cast f.pattern.keep i j k h
  unfold w
  linarith

theorem layer_mem {x : V} {r : ℚ} : x ∈ f.layer r ↔
    ∀ i, f.e.repr x i ≠ 0 → f.w i = r := by
  rw [layer,Basis.mem_span_image]
  exact ⟨fun h i n => h (Finsupp.mem_support_iff.mpr n),
    fun h i n => h i (Finsupp.mem_support_iff.mp n)⟩

theorem first_le : t.first ≤ f.layer 1 := by
  intro x hx
  apply f.layer_mem.mpr
  intro i n
  exact f.full (le_antisymm (f.d.b.top _) ((f.d.top_iff.mpr hx).ge.trans (f.fits _ i n)))

end Frame

end QINilpotent.PaperI.Flag

module

public import QINilpotent.PaperII.AuditGrading.Scaling

/-! The tail sums give a central filtration. Applying the subalgebra theorem to the graph integrates the dilation in exponential coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Layers
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {W : ℕ → Submodule ℝ L} {c : ℕ}
    (h : Layers e i W c)

def tail (W : ℕ → Submodule ℝ L) (n : ℕ) := ⨆ j : {m : ℕ // n ≤ m}, W j.val

theorem included {j n : ℕ} (a : n ≤ j) : W j ≤ tail W n :=
  le_iSup (fun k : {m : ℕ // n ≤ m} => W k.val) ⟨j,a⟩

noncomputable def central : CentralFiltration e c where
  smooth := h.smooth
  stage := tail W
  start := top_unique (h.total ▸ iSup_le (fun j => included (Nat.zero_le j)) : ⊤ ≤ tail W 0)
  stop := bot_unique (iSup_le fun j => (h.high j.property).le)
  nested := fun _ _ b => iSup_le fun j => included (b.trans j.property)
  lower x p y a := by
    induction x using h.induction with
    | zero => simp
    | add x z b d => rw [map_add,add_apply]; exact Submodule.add_mem _ b d
    | mem j x m =>
      unfold tail at a
      induction a using Submodule.iSup_induction' _ with
      | zero => simp
      | add x z _ _ b d => rw [map_add]; exact Submodule.add_mem _ b d
      | mem k y n =>
        exact included (Nat.succ_le_succ (k.property.trans (Nat.le_add_left _ _))) (h.ad m n)

variable [FiniteDimensional ℝ L]

theorem product (r : ℝ) (x y : L) :
    h.linear r (e.product (x,y)) = e.product (h.linear r x,h.linear r y) := by
  let C := h.central
  have stable : (C.pairChart C).closedUnder (h.linear r).graph := by
    rintro ⟨x,u⟩ hu ⟨y,v⟩ hv
    change u = h.linear r x at hu
    change v = h.linear r y at hv
    rw [C.pair_ad]
    change e.ad u v = h.linear r (e.ad x y)
    rw [hu,hv,h.bracket]
  exact ((C.pair C).product_mem stable (x := (x,h.linear r x)) (y := (y,h.linear r y)) rfl rfl :
    e.product (h.linear r x,h.linear r y) = h.linear r (e.product (x,y))).symm

end QINilpotent.PaperII.Audit.Layers

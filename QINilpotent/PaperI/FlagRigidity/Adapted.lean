module

public import QINilpotent.PaperI.FlagRigidity.Injective
public import Mathlib.Tactic.Linarith

/-! Maximising the total weight gives a basis adapted to all upper levels at once. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

theorem maximise {α : Type*} {f : α → ℝ} (h : (Set.range f).Finite) (a : α) :
    ∃ x, ∀ y, f y ≤ f x := by
  obtain ⟨v,m,l⟩ := h.toFinset.exists_max_image id
    ⟨_,h.mem_toFinset.mpr (mem_range_self a)⟩
  obtain ⟨x,rfl⟩ := h.mem_toFinset.mp m
  exact ⟨x, fun y => l _ (h.mem_toFinset.mpr (mem_range_self y))⟩

def Adapted (b : Basis ι ℝ E) (w : E → ℝ) : Prop :=
  ∀ x i, b.repr x i ≠ 0 → w x ≤ w (b i)

theorem Adapted.span {b : Basis ι ℝ E} {w : E → ℝ} (h : Adapted b w) (x : E) :
    x ∈ Submodule.span ℝ (b '' {i | w x ≤ w (b i)}) := by
  exact b.mem_span_image.mpr fun i hi => h x i (Finsupp.mem_support_iff.mp hi)

variable [FiniteDimensional ℝ E]

theorem replace_vector (b : Basis ι ℝ E) (x : E) (i : ι) (nz : b.repr x i ≠ 0) :
    ∃ c : Basis ι ℝ E, c i = x ∧ ∀ j, j ≠ i → c j = b j := by
  let L : E →ₗ[ℝ] E := LinearMap.id + (b.coord i).smulRight (x - b i)
  have e (y : E) : L y = y + b.repr y i • (x - b i) := rfl
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have d := congrArg (b.coord i) hy
    simp [e,Basis.coord_apply] at d
    have n : b.repr y i = 0 := (mul_eq_zero.mp
      (show b.repr y i * b.repr x i = 0 by linarith)).resolve_right nz
    simpa [e,n] using hy
  refine ⟨b.map (LinearEquiv.ofInjectiveEndo L inj),?_,?_⟩
  · change L (b i) = x
    simp [e]
  · intro j h
    change L (b j) = _
    simp [e,Finsupp.single_eq_of_ne h.symm]

theorem adapted_exists {w : E → ℝ} (hw : (Set.range w).Finite) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, Adapted b w := by
  let I := Fin (finrank ℝ E)
  let score := fun b : Basis I ℝ E => ∑ i, w (b i)
  have f : (Set.range score).Finite := by
    let := hw.fintype
    refine (Set.finite_range (fun c : I → Set.range w => ∑ i, (c i).val)).subset ?_
    rintro _ ⟨b,rfl⟩
    exact ⟨fun i => ⟨_,mem_range_self (b i)⟩,rfl⟩
  obtain ⟨b,hb⟩ := maximise f (Module.finBasis ℝ E)
  refine ⟨b,fun x i n => ?_⟩
  by_contra! h
  obtain ⟨c,e,q⟩ := replace_vector b x i n
  apply (hb c).not_gt
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,e.symm ▸ h⟩
  intro j _
  by_cases d : j = i
  · rw [d,e]
    exact h.le
  · rw [q j d]

end QINilpotent.PaperI.Flag

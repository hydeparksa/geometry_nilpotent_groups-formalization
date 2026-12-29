module

public import QINilpotent.PaperII.SymbolPresentationFree.Words

/-! Bracket length is a direct grading, detected by doubling the generators. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open scoped TensorProduct

variable {E Y W : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {j k n q : ℕ}

variable {x : Free E}

noncomputable def scale (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (r : ℂ) :
    Free E →ₗ⁅ℂ⁆ Free E := lift (r • generator E)

theorem Monomial.scaled (m : Monomial E n x) (t : ℂ) : scale E t x = t^n • x := by
  induction m with
  | single v => rw [scale,lift_generator,LinearMap.smul_apply,pow_one]
  | bracket _ _ p q => rw [LieHom.map_lie,p,q,smul_lie,lie_smul,smul_smul,pow_add]

theorem scaled (m : x ∈ part E n) (t : ℂ) : scale E t x = t^n • x := by
  induction m using Submodule.span_induction with
  | mem _ v => exact Monomial.scaled v t
  | zero => rw [map_zero,smul_zero]
  | add u v _ _ p q => rw [map_add,p,q,smul_add]
  | smul a u _ p => rw [map_smul,p,smul_comm]

theorem independent (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    iSupIndep (part E) := by
  have t : Function.Injective (fun n : ℕ => (2 : ℂ)^n) := by
    intro m n e
    apply (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow,Complex.ofReal_ofNat] using e
  exact ((Module.End.eigenspaces_iSupIndep (scale E 2).toLinearMap).comp t).mono
    (fun _ _ h => Module.End.mem_eigenspace_iff.mpr (scaled h _))

theorem grading (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    DirectSum.IsInternal (part E) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨independent E,spans E⟩

theorem complementary (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (q : ℕ) :
    IsCompl (part E q) (⨆ k, ⨆ _ : k ≠ q, part E k) := by
  refine ⟨independent E q,codisjoint_iff.mpr (top_unique ?_)⟩
  rw [← spans E]
  apply iSup_le
  intro k
  by_cases h : k = q
  · rw [h];exact le_sup_left
  exact le_sup_of_le_right (le_iSup_of_le k (le_iSup_of_le h le_rfl))

noncomputable def proj (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (q : ℕ) :
    End ℂ (Free E) := Submodule.projection _ _ (complementary E q)

theorem proj_on (m : x ∈ part E q) : proj E q x = x :=
  Submodule.projection_apply_of_mem_left _ m

theorem proj_off (m : x ∈ part E k) (t : k ≠ q) : proj E q x = 0 :=
  Submodule.projection_apply_of_mem_right (complementary E q)
    ((le_iSup_of_le k (le_iSup_of_le t le_rfl) :
      part E k ≤ ⨆ j, ⨆ _ : j ≠ q, part E j) m)

end SymbolComplex.Presentation

end QINilpotent.PaperII

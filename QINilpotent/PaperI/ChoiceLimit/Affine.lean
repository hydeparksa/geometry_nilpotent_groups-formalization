module

public import QINilpotent.PaperI.ChoiceLimit.Extend

/-! The equations of the affine space and the restriction obtained by prescribing a marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {F : Space S → W} {P : ℕ → Space S} {c y : W}

namespace Exhaustion
variable (A : Exhaustion e S)

noncomputable def values (F : Space S → W) (c : W) : AffineSubspace ℝ W where
  carrier := { y | ∀ l ∈ A.tests F, l y = l c + ∑' i, l (F (A.band i)) }
  smul_vsub_vadd_mem' := by
    intro t a b d ha hb hd l hl
    change l (t • (a - b) + d) = _
    rw [map_add,map_smul,map_sub,ha l hl,hb l hl,sub_self,smul_zero,zero_add,hd l hl]

theorem mem_values (hF : Readable e F) :
    y ∈ A.values F c ↔ ∀ l : Dual ℝ W, Summable (A.variation (fun M => l (F M))) →
      l y = l c + ∑' i, l (F (A.band i)) :=
  ⟨fun h l hl => h l ((A.tests_iff hF l).mpr hl),fun h l hl => h l ((A.tests_iff hF l).mp hl)⟩

end Exhaustion

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def slice (s : AffineSubspace ℝ W) (p : W →ₗ[ℝ] V) (x : V) : AffineSubspace ℝ W where
  carrier := { y | y ∈ s ∧ p y = x }
  smul_vsub_vadd_mem' := by
    intro t a b d ha hb hd
    refine ⟨s.smul_vsub_vadd_mem t ha.1 hb.1 hd.1,?_⟩
    change p (t • (a - b) + d) = _
    rw [map_add,map_smul,map_sub,ha.2,hb.2,sub_self,smul_zero,zero_add,hd.2]

variable [FiniteDimensional ℝ W]

def From (P : ℕ → Space S) (F : Space S → W) (c y : W) : Prop :=
  ∃ Λ : Dual ℝ (ℕ → ℝ), Extends Λ ∧ c + vectorLimit Λ (F ∘ P) = y

def Attainable (e : ExpChart G L) (F : Space S → W) (c y : W) : Prop :=
  ∃ P : ℕ → Space S, Common e P ∧ From P F c y

omit [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem From.iff_eval :
    From P F c y ↔ ∃ Λ : Dual ℝ (ℕ → ℝ), Extends Λ ∧
      ∀ l : Dual ℝ W, l y = l c + Λ (fun n => l (F (P n))) := by
  constructor
  · rintro ⟨Λ,h,rfl⟩
    exact ⟨Λ,h,fun l => by rw [map_add,vectorLimit_eval]; rfl⟩
  rintro ⟨Λ,h,q⟩
  refine ⟨Λ,h,(evalEquiv ℝ W).injective (LinearMap.ext fun l => ?_)⟩
  change l (c + vectorLimit Λ (F ∘ P)) = l y
  rw [map_add,vectorLimit_eval,q]
  rfl

end QINilpotent.PaperI.Choices

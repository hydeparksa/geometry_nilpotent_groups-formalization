module

public import QINilpotent.PaperI.CutSpaces.Projection

/-! Successive central factors act centrally on the preceding fixed subspace. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Action G E}
namespace Space
open Subgroup
open scoped commutatorElement

def fixed (S : Action G E) (N : Subgroup G) [N.Normal] : Space S where
  W := {
    carrier := {x | ∀ g ∈ N, S.T g x = x}
    zero_mem' := fun g _ => map_zero _
    add_mem' := fun {x y} hx hy g hg => by rw [map_add, hx g hg, hy g hg]
    smul_mem' := fun r x hx g hg => by rw [map_smul, hx g hg] }
  closed := by
    change IsClosed {x | ∀ g ∈ N, S.T g x = x}
    simp only [ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq (S.T g).continuous continuous_id
  stable := by
    intro g x hx z hz
    have h : S.T (g⁻¹*z*g) x = x := hx _ (Subgroup.Normal.conj_mem'
      (inferInstance : N.Normal) z hz g)
    rw [S.mul, S.mul] at h
    simpa only [S.apply_inv] using congrArg (S.T g) h

theorem mem_fixed (N : Subgroup G) [N.Normal] (x : E) :
    x ∈ (fixed S N).W ↔ ∀ g ∈ N, S.T g x = x := Iff.rfl

theorem central {n : ℕ} {z : G} (hz : z ∈ upperCentralSeries G (n+1)) (g : G) {x : E}
    (hx : x ∈ (fixed S (upperCentralSeries G n)).W) :
    S.T g (S.T z x) = S.T z (S.T g x) := by
  have hh := (fixed S (upperCentralSeries G n)).stable g _ <|
    (fixed S (upperCentralSeries G n)).stable z _ hx
  have h := (mem_fixed _ _).1 hh _ (mem_upperCentralSeries_succ_iff.mp hz g)
  rw [commutatorElement_def, S.mul, S.mul, S.mul, S.inv_apply, S.inv_apply] at h
  exact h.symm

variable (M : Space S)

def T (g : G) : M.W →L[ℝ] M.W := (S.T g).restrict (M.stable g)

@[simp] theorem coe_T (g : G) (x : M.W) : ↑(M.T g x) = S.T g x := rfl

theorem restricted {n : ℕ} {z : G} (hz : z ∈ upperCentralSeries G (n+1))
    (h : M.W ≤ (fixed S (upperCentralSeries G n)).W) (g : G) :
    Commute (M.T g) (M.T z) := by
  show M.T g * M.T z = M.T z * M.T g
  exact DFunLike.ext _ _ fun x => Subtype.ext (central hz g (h x.property))

end Space

end QINilpotent.PaperI.Cuts

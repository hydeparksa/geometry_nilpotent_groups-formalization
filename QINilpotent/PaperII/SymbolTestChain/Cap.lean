module

public import QINilpotent.PaperII.Neutral.Cancel
public import QINilpotent.PaperII.Neutral.Boundary
public import QINilpotent.PaperII.Forms.Target
public import QINilpotent.PaperII.SymbolTestModule.Finite

/-! Contraction of chains with a covector, dual to exterior multiplication. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n j : ℕ} {x y : L} {ξ η : L →L[ℝ] ℝ}
    {C : Chain L n} {B : Chain L (n+1)} {u : Fin n → L}

noncomputable def cap (ξ : L →L[ℝ] ℝ) (n : ℕ) :
    Chain L (n+1) →ₗ[ℝ] Chain L n := by
  let f : Form L n →ₗ[ℝ] Form L (n+1) := {
    toFun := wedge ξ
    map_add' := by
      intro a b
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [wedge_apply,add_apply,mul_add,smul_add,Finset.sum_add_distrib]
    map_smul' := fun t a => wedge_smul_right t ξ a }
  exact {
    toFun := fun C => C.comp f.toContinuousLinearMap
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem cap_apply (ξ : L →L[ℝ] ℝ) (B : Chain L (n+1)) (a : Form L n) :
    cap ξ n B a = B (wedge ξ a) := rfl

theorem cap_scale (t : ℝ) (ξ : L →L[ℝ] ℝ) (B : Chain L (n+1)) :
    cap (t • ξ) n B = t • cap ξ n B := by
  apply ContinuousLinearMap.ext
  intro a
  change B (wedge (t • ξ) a) = t • B (wedge ξ a)
  rw [wedge_smul,map_smul]

theorem cap_add (ξ η : L →L[ℝ] ℝ) (B : Chain L (n+1)) :
    cap (ξ+η) n B = cap ξ n B + cap η n B := by
  apply ContinuousLinearMap.ext
  intro a
  change B (wedge (ξ+η) a) = B (wedge ξ a) + B (wedge η a)
  rw [wedge_add,map_add]

theorem cap_natural (A : L →L[ℝ] L) (ξ : L →L[ℝ] ℝ) (B : Chain L (n+1)) :
    cap ξ n (pushChain A _ B) = pushChain A _ (cap (ξ.comp A) n B) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [cap_apply,Homology.push_apply,wedge_pull,Homology.push_apply,cap_apply]

theorem cap_simple (ξ : L →L[ℝ] ℝ) (v : Fin (n+1) → L) :
    cap ξ n (simple v) =
      ∑ j : Fin (n+1), (-1)^j.val • (ξ (v j) • simple (j.removeNth v)) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [cap_apply,simple_apply,wedge_apply,sum_apply]
  rfl

theorem cap_part {N : Submodule ℝ L} (h : ∀ v ∈ N, ξ v = 0)
    (b : B ∈ part N (n+1)) : cap ξ n B = 0 := by
  suffices part N (n+1) ≤ (cap ξ n).ker from this b
  apply part_le
  intro v hv
  rw [LinearMap.mem_ker,cap_simple]
  exact Finset.sum_eq_zero fun j _ => by rw [h _ (hv j),zero_smul,smul_zero]

end SymbolTest

end QINilpotent.PaperII

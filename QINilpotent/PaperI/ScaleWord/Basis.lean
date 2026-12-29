module

public import QINilpotent.PaperI.ScaleWord.Axes

/-! Multiplying a finite family of centred words gives an invertible first variation. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology PaperII
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

def Realises (A : L → L) := ∃ f, P.Word f ∧ Centred f ∧ Tangent f A

theorem realises_sum {ι : Type*} (A : ι → L → L) (h : ∀ i, P.Realises (A i)) (s : Finset ι) :
    P.Realises (fun v => ∑ i ∈ s, A i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_,P.word_zero,fun _ => rfl,fun _ => ?_⟩
    simp only [Finset.sum_empty]
    exact hasDerivAt_const _ _
  | insert i s hi ih =>
    obtain ⟨f,wf,zf,df⟩ := h i
    obtain ⟨g,wg,zg,dg⟩ := ih
    simp only [Finset.sum_insert hi]
    refine ⟨_,wf.join wg,fun t => ?_,Tangent.join P df dg zf zg⟩
    simp only [zf t,zg t,P.prod_left]

theorem realises_id : P.Realises id := by
  obtain ⟨b,hb,hs,li⟩ := exists_linearIndependent ℝ {y | P.Axis y}
  have top : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : b → L)) := by
    rw [Subtype.range_coe,hs,P.axes]
  let a := Basis.mk li top
  have : Finite b := li.finite
  let := Fintype.ofFinite b
  let A (i : b) (v : L) := a.equivFun v i • a i
  have h (i : b) : P.Realises (A i) := by
    have mem : P.Axis (a i) := by rw [show a i = i.val from Basis.mk_apply li top i]; exact hb i.property
    exact mem.tangent ((LinearMap.proj i).comp a.equivFun.toLinearMap)
  have he : (fun v => ∑ i, A i v) = id := funext a.sum_equivFun
  rw [← he]
  exact P.realises_sum A h Finset.univ

end Split

end QINilpotent.PaperI.Scaling

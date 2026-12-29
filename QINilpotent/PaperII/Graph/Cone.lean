module

public import QINilpotent.PaperII.Graph.Defect

/-! A family of Borel weights on the space of lines. Each
weight selects an open double cone. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v w : V} {ξ η : V →L[ℝ] ℝ}

open Classical in
noncomputable def cone (ξ η : V →L[ℝ] ℝ) (U : Submodule ℝ V) : ℝ :=
  if ∃ v ∈ U, |ξ v| < |η v| then 1 else 0

theorem cone_line (ξ η : V →L[ℝ] ℝ) (v : V) :
    cone ξ η (Submodule.span ℝ ({v} : Set V)) = if |ξ v| < |η v| then 1 else 0 := by
  classical
  have eq : (∃ z ∈ Submodule.span ℝ ({v} : Set V), |ξ z| < |η z|) ↔ |ξ v| < |η v| := by
    constructor
    · rintro ⟨z,hz,p⟩
      obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul] at p
      exact lt_of_mul_lt_mul_left p (abs_nonneg _)
    exact fun h => ⟨v,Submodule.mem_span_singleton_self _,h⟩
  simp [cone,eq]

theorem cone_weight [MeasurableSpace V] [BorelSpace V] (ξ η : V →L[ℝ] ℝ) :
    Weight 1 (cone ξ η) := by
  classical
  refine ⟨⟨1,fun U => ?_⟩,?_⟩
  · unfold cone
    split <;> simp
  have e (u : Fin 1 → V) : range u = {u 0} := by
    rw [show u = fun _ => u 0 by funext j; fin_cases j; rfl,range_const]
  simp_rw [e,cone_line]
  have m (p : V →L[ℝ] ℝ) : Measurable (fun u : Fin 1 → V => |p (u 0)|) :=
    (show Continuous (fun u : Fin 1 → V => |p (u 0)|) by fun_prop).measurable
  exact Measurable.ite (measurableSet_lt (m ξ) (m η)) measurable_const measurable_const

theorem selected (h : |ξ v| < |η v|) (k : |η w| < |ξ w|) (l : |η (v+w)| < |ξ (v+w)|) :
    probe (cone ξ η) η (v+w) - probe (cone ξ η) η v - probe (cone ξ η) η w ≠ 0 := by
  have t : η v ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt h)
  simp only [probe,cone_line,ite_eq_left h,ite_eq_right k.not_gt,ite_eq_right l.not_gt]
  simp [t]

variable [FiniteDimensional ℝ V]

theorem two_forms (h : LinearIndependent ℝ ![v,w]) :
    ∃ ξ η : V →L[ℝ] ℝ, ξ v = 0 ∧ ξ w = 2 ∧ η v = 1 ∧ η w = 0 := by
  have t : (pairMap v w).toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun s hs => ?_
    have eq := Fintype.linearIndependent_iff.mp h ![s.1,s.2] (by
      rw [Fin.sum_univ_two]; exact hs)
    exact Prod.ext (eq 0) (eq 1)
  obtain ⟨P,hP⟩ := (pairMap v w).toLinearMap.exists_leftInverse_of_injective t
  have e (s) : P (pairMap v w s) = s := DFunLike.congr_fun hP s
  have a : P v = (1,0) := by simpa [pair_apply] using e (1,0)
  have b : P w = (0,1) := by simpa [pair_apply] using e (0,1)
  refine ⟨(2:ℝ) • ((LinearMap.snd ℝ ℝ ℝ).comp P).toContinuousLinearMap,
    ((LinearMap.fst ℝ ℝ ℝ).comp P).toContinuousLinearMap,?_⟩
  simp [a,b]

open TopologicalSpace

noncomputable def probes (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] := denseSeq ((V →L[ℝ] ℝ) × (V →L[ℝ] ℝ))

theorem cone_detect (h : LinearIndependent ℝ ![v,w]) :
    ∃ n : ℕ, let p := probes V n
             let f := probe (cone p.1 p.2) p.2
             f (v+w) - f v - f w ≠ 0 := by
  let S : Set ((V →L[ℝ] ℝ) × (V →L[ℝ] ℝ)) :=
    {p | |p.1 v| < |p.2 v|} ∩ {p | |p.2 w| < |p.1 w|} ∩ {p | |p.2 (v+w)| < |p.1 (v+w)|}
  have o : IsOpen S := by
    unfold S
    apply IsOpen.inter
    · apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
    apply isOpen_lt <;> fun_prop
  obtain ⟨ξ,η,p,q,r,s⟩ := two_forms h
  have ne : S.Nonempty := ⟨(ξ,η),by norm_num [S,p,q,r,s]⟩
  obtain ⟨n,⟨a,b⟩,c⟩ := (denseRange_denseSeq _).exists_mem_open o ne
  exact ⟨n,selected a b c⟩

end QINilpotent.PaperII.Graph

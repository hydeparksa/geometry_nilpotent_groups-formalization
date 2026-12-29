module

public import QINilpotent.PaperI.ExampleJets.Raw

/-! Properness keeps a sequence of preimages in a compact set, proving surjectivity of the limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal


namespace Iteration
variable {Ω : Type} (P : Iteration Ω)

theorem onto (o : Ω) : Function.Surjective (P.map o) := by
  intro g
  choose x hx using fun i => (P.bi o i).surj g
  have bound (i : ℕ) : length e (x i) ≤ P.K * length e g := by
    simpa [P.based,hx] using (P.bi o i).lower 1 (x i)
  obtain ⟨y,_,n,hn,hy⟩ := (proper _).tendsto_subseq (x := x) bound
  exact ⟨y,tendsto_nhds_unique (P.joint o hn.tendsto_atTop hy) (by simp [hx])⟩

theorem bilip (o : Ω) : Bi e (P.map o) P.K := by
  let _ := Paths.metric e Heis.smooth
  refine ⟨(P.bi o 0).unit,fun x y => ?_,fun x y => ?_,P.onto o⟩
  · exact le_of_tendsto ((P.point o x).dist (P.point o y))
      (Eventually.of_forall fun i => (P.bi o i).upper x y)
  exact ge_of_tendsto (((P.point o x).dist (P.point o y)).const_mul P.K)
    (Eventually.of_forall fun i => (P.bi o i).lower x y)

theorem horizontal {o : Ω} {g : H} {v : V}
    (h : ∀ i, (P.B o i g v).2 = 0) : (P.limit o g v).2 = 0 := by
  have hc : Continuous (fun w : FrameMap => (w v).2) := by fun_prop
  exact tendsto_nhds_unique ((hc.tendsto _).comp ((P.tends o).tendsto_at g))
    (by simp [Function.comp_def,h])

end Iteration


end QINilpotent.PaperI.Examples.Heis

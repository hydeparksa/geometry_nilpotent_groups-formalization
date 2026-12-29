module

public import QINilpotent.PaperII.AuditExamples.Grading

/-! Independent horizontal generators give the entire second layer. Their brackets with this line generate the whole central quotient. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (q : Plane →ₗ[ℝ] Z)

noncomputable def X : Plane := (1,0)

noncomputable def Y : Plane := (0,1)

theorem XY : area X Y = 1 := by norm_num [X,Y,area]

theorem pair (v w : Plane) :
    (e q).ad (incl Z v) (incl Z w) = second Z (area v w) := by
  simp [ad,bracket,incl,second]

theorem next (v : Plane) (t : ℝ) :
    (e q).ad (incl Z v) (second Z t) = third Z (q (t • v)) := by
  simp [ad,bracket,incl,second,third,area]

theorem last (v : Plane) (z : Z) : (e q).ad (incl Z v) (third Z z) = 0 := by
  simp [ad,bracket,incl,third,area]

theorem generated (s : Function.Surjective q) (j : ℕ) :
    layers Z (j+1) = Submodule.span ℝ
      {z | ∃ v y, y ∈ layers Z j ∧ (e q).ad (incl Z v) y = z} := by
  apply le_antisymm
  · intro x a
    match j with
    | 0 =>
      obtain ⟨t,rfl⟩ : x ∈ (second Z).range := a
      exact Submodule.subset_span ⟨X,incl Z (0,t),⟨_,rfl⟩,by simp [pair,X,area]⟩
    | 1 =>
      obtain ⟨z,rfl⟩ : x ∈ (third Z).range := a
      obtain ⟨v,rfl⟩ := s z
      exact Submodule.subset_span ⟨v,second Z 1,⟨_,rfl⟩,by simp [next]⟩
    | _+2 =>
      have z : x = 0 := a
      rw [z]
      exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨v,y,hy,rfl⟩
  match j with
  | 0 =>
    obtain ⟨w,rfl⟩ : y ∈ (incl Z).range := hy
    exact ⟨_,(pair q v w).symm⟩
  | 1 =>
    obtain ⟨w,rfl⟩ : y ∈ (second Z).range := hy
    exact ⟨_,(next q v w).symm⟩
  | 2 =>
    obtain ⟨w,rfl⟩ : y ∈ (third Z).range := hy
    rw [last]
    exact Submodule.zero_mem _
  | _+3 =>
    rw [layers,Submodule.mem_bot] at hy
    rw [hy,map_zero]
    exact Submodule.zero_mem _

theorem grading (s : Function.Surjective q) : Layers (e q) (incl Z) (layers Z) 3 :=
  ⟨smooth q,fun _ _ d => congrArg Prod.fst d,rfl,generated q s,total,direct,rfl⟩

end QINilpotent.PaperII.Audit.Examples

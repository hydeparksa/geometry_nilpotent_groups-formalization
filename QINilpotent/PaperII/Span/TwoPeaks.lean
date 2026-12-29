module

public import QINilpotent.PaperII.Span.TieBreak
public import QINilpotent.PaperII.Face.Minimal

/-! Tilt the common exposed face to an edge at the original
vertex. A root inactive there but active elsewhere gives a positive
slope. Choosing a unique such maximiser avoids a path through
chambers. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V} {H Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

theorem Family.select (f : Family G D μ S) (m : ν ∈ S) (n : ν ≠ μ)
    (b : ∀ γ ∈ S \ {μ}, γ ≠ ν → slope D μ γ H < slope D μ ν H) :
    ∃ (Y : T) (r : ℝ), Exposes Y r {μ,ν} := by
  let s := slope D μ ν H
  let Z := H + s • D
  have t : ν Z = μ Z := (slope_eq (f.wins m n)).mp rfl
  have strict (γ) (g : γ ∈ S) (d : γ ≠ μ) (k : γ ≠ ν) : γ Z < μ Z := by
    have q := b γ ⟨g,d⟩ k
    exact ((slope_le (f.wins g d)).mp q.le).lt_of_ne (mt (slope_eq (f.wins g d)).mpr q.ne)
  have le (γ) (g : γ ∈ S) : γ Z ≤ μ Z := by
    by_cases h : γ = μ
    · exact h ▸ le_rfl
    by_cases k : γ = ν
    · exact k ▸ t.le
    exact (strict γ g h k).le
  obtain ⟨u,_,d⟩ := Face.tilt f.torus f.exposes Z (μ Z) le
  have eq : {γ ∈ S | γ Z = μ Z} = {μ,ν} := by
    ext γ
    simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
    refine ⟨fun p => ?_,?_⟩
    · by_contra! h
      exact (strict γ p.1 h.1 h.2).ne p.2
    rintro (rfl|rfl)
    · exact ⟨f.first,rfl⟩
    exact ⟨m,t⟩
  rw [eq] at d
  exact ⟨_,_,d⟩

theorem Family.two_peaks (f : Family G D μ S)
    (different : ¬ ∀ ν ∈ S, active G D ν = active G D μ) :
    ∃ ν ∈ S, active G D ν ≠ active G D μ ∧ ∃ (Y : T) (r : ℝ), Exposes Y r {μ,ν} := by
  push Not at different
  obtain ⟨γ,g,n⟩ := different
  obtain ⟨α,a,b⟩ := f.difference g f.first n
  have zero := (f.nonneg (f.top.highest G) a.1).eq_of_not_lt (fun p => b ⟨a.1,p⟩)
  have ne : γ ≠ μ := fun e => n (congrArg (active G D) e)
  let R := slope D μ '' (S \ {μ})
  have fin : R.Finite := f.finite.sdiff.image _
  have win : 0 < slope D μ γ (sharp T α) := by
    rw [slope_apply,← zero,sub_zero]
    exact div_pos a.2 (sub_pos.mpr (f.wins g ne))
  obtain ⟨_,⟨ν,m,rfl⟩,p,H,h⟩ := unique_max fin
    ⟨_,mem_image_of_mem _ (show γ ∈ S \ {μ} from ⟨g,ne⟩),win⟩
  refine ⟨ν,m.1,fun e => b ?_,f.select (H := H) m.1 m.2 ?_⟩
  · rw [← e]
    rw [slope_apply,← zero,sub_zero] at p
    rw [lt_div_iff₀ (sub_pos.mpr (f.wins m.1 m.2)),zero_mul] at p
    exact ⟨a.1,p⟩
  exact fun β w k => h _ (mem_image_of_mem _ w) (fun d => k (f.slope_inj w m d))

end QINilpotent.PaperII.Span

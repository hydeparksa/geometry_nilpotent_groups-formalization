module

public import QINilpotent.PaperI.FlagLimit.Closed

/-! Choose one frame and rational exponents preserving detection at that frame. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology

variable {ι : Type*}

theorem Retains.rational [Finite ι] {θ : ℝ} {a w : ι → ℝ} (h : Retains θ a w) :
    ∃ q : ι → ℚ, Retains θ a (fun i => (q i : ℝ)) := by
  let c := fun p : ι × ι × ι => w p.1 + w p.2.1 + w p.2.2
  let f := (((Set.finite_range w).union (Set.finite_range c)).insert 1).insert 0
  obtain ⟨L,one,m⟩ := rational_order f
  let S := insert 0 (insert 1 (Set.range w ∪ Set.range c))
  have z : (0 : ℝ) ∈ S := mem_insert _ _
  have o : (1 : ℝ) ∈ S := Or.inr (mem_insert _ _)
  have v (i : ι) : w i ∈ S := .inr (.inr (.inl (mem_range_self _)))
  have u (i j k : ι) : w i + w j + w k ∈ S := .inr (.inr (.inr (mem_range_self (i,j,k))))
  refine ⟨fun i => L (w i),⟨?_,?_,?_,?_,?_⟩⟩
  · intro i
    have l := m z (v i) (h.bound i).1
    have r := m (v i) o (h.bound i).2
    rw [map_zero] at l
    rw [one] at r
    exact ⟨by exact_mod_cast l,by exact_mod_cast r⟩
  · intro i e
    simp [h.one i e,one]
  · intro i j e
    exact_mod_cast m (v i) (v j) (h.order i j e)
  · intro i j k e
    have l := m (u i j k) o (h.upper i j k e)
    rw [map_add,map_add,one] at l
    exact_mod_cast l
  · intro i j k e
    have l := congrArg L (h.keep i j k e)
    rw [map_add,map_add,one] at l
    exact_mod_cast l

theorem choose_exponents [Finite ι] {θ : ℕ → ℝ} {a : ℕ → ι → ℝ}
    (t : Tendsto θ atTop (𝓝 1)) (h : ∀ n i, a n i ∈ Icc (0 : ℝ) 1) :
    ∃ n, ∃ q : ι → ℚ, Retains (θ n) (a n) (fun i => (q i : ℝ)) := by
  have b (n : ℕ) : a n ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨fun i => (h n i).1,fun i => (h n i).2⟩
  obtain ⟨w,u,φ,v,l⟩ := isCompact_Icc.tendsto_subseq b
  obtain ⟨n,k⟩ := (closed_patterns (t.comp v.tendsto_atTop) l
    (fun i => ⟨u.1 i,u.2 i⟩)).exists
  exact ⟨φ n,k.rational⟩

end QINilpotent.PaperI.Flag

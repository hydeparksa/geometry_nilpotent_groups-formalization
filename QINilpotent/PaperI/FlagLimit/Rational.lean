module

public import QINilpotent.PaperI.FlagFixed.Asymmetric

/-! Preserve finitely many inequalities with a rational linear functional. This removes the need to follow rational functions through a possibly singular limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology

variable {ι : Type*}

theorem constr_cont (b : Basis ι ℚ ℝ) (x : ℝ) :
    Continuous (fun v : ι → ℝ => b.constr ℚ v x) := by
  simp only [Basis.constr_apply,Finsupp.sum,Rat.smul_def]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem rational_positive {s : Set ℝ} (f : s.Finite) (h : ∀ x ∈ s, 0 < x) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ s, 0 < L x := by
  classical
  let I := Free.ChooseBasisIndex ℚ ℝ
  let b := Free.chooseBasis ℚ ℝ
  let U := ⋂ x ∈ f.toFinset, {v : I → ℝ | 0 < b.constr ℚ v x}
  have o : IsOpen U := isOpen_biInter_finset fun x _ =>
    isOpen_lt continuous_const (constr_cont b x)
  have e : b.constr ℚ (⇑b) = LinearMap.id := b.constr_self ℚ (LinearMap.id : ℝ →ₗ[ℚ] ℝ)
  have m : (⇑b) ∈ U := by
    refine mem_iInter₂.mpr fun x hx => ?_
    change 0 < b.constr ℚ _ x
    rw [e]
    exact h x (f.mem_toFinset.mp hx)
  have d : DenseRange (fun v : I → ℚ => fun i => (v i : ℝ)) :=
    DenseRange.piMap (f := fun _ : I => fun q : ℚ => (q : ℝ)) fun _ => Rat.denseRange_cast
  obtain ⟨u,w⟩ := d.exists_mem_open o ⟨_,m⟩
  refine ⟨b.constr ℚ u,fun x hx => ?_⟩
  have v : 0 < b.constr ℚ (fun i => (u i : ℝ)) x :=
    mem_iInter₂.mp w x (f.mem_toFinset.mpr hx)
  have j : ((b.constr ℚ u x : ℚ) : ℝ) = b.constr ℚ (fun i => (u i : ℝ)) x := by
    simp [Basis.constr_apply,Finsupp.sum,Rat.smul_def]
  rw [← j] at v
  exact_mod_cast v

theorem rational_order {s : Set ℝ} (f : s.Finite) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, L 1 = 1 ∧ MonotoneOn L s := by
  let d := ((f.prod f).image fun p => p.2 - p.1).inter_of_left (Ioi (0 : ℝ))
  obtain ⟨L,h⟩ := rational_positive (d.insert 1) (by
    rintro x (rfl | m)
    · exact zero_lt_one
    · exact m.2)
  have p := h 1 (mem_insert _ _)
  refine ⟨(L 1)⁻¹ • L,?_,?_⟩
  · simp [p.ne']
  · intro x hx y hy k
    rcases k.eq_or_lt with rfl | l
    · exact le_rfl
    have q := h (y-x) (.inr ⟨⟨(x,y),⟨hx,hy⟩,rfl⟩,sub_pos.mpr l⟩)
    rw [map_sub] at q
    exact mul_le_mul_of_nonneg_left (sub_pos.mp q).le (inv_nonneg.mpr p.le)

end QINilpotent.PaperI.Flag

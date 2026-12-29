module

public import QINilpotent.PaperII.Parabolic.Bottom
public import QINilpotent.PaperII.Edge.Conclusion

/-! Every non-empty union of components contains an active
node. A one-dimensional root space has no double. -/
@[expose] public section
namespace QINilpotent.PaperII.Parabolic
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

theorem Generated.active_iff (_g : Generated G D μ) (a : α ∈ positive G D) :
    α ∈ active G D μ ↔ 0 < μ (coroot α) := by
  rw [active,mem_ofPred_eq,Edge.evaluate (ne_of_positive a),and_iff_right a,
    mul_pos_iff_of_pos_right (factor_pos (ne_of_positive a))]

theorem Generated.mark (g : Generated G D μ) (a : α ∈ positive G D) :
    ∃ n : ℕ, μ (coroot α) = n := by
  obtain ⟨X,u⟩ := unit_exists a
  obtain ⟨x,m,n⟩ := mem_weights.mp g.highest.occurs
  obtain ⟨k,w,_⟩ := u.length g.toChamber (ne_of_positive a) (mem_hSpace.mp m (coroot α))
    (g.highest.kills (g.torus.adj_lowering g.closed g.polar
      (mem_lowering (by rw [LinearMap.neg_apply]; exact neg_lt_zero.mpr a.1) u.1)) m) n
  exact ⟨k,w⟩

theorem Generated.component (g : Generated G D μ) (j : J ⊆ nodes G D) (n : J.Nonempty)
    (link : ∀ α ∈ J, ∀ β ∈ nodes G D, β (sharp T α) < 0 → β ∈ J) :
    ∃ α ∈ J, α ∈ active G D μ := by
  by_contra! h
  let W : Submodule ℝ V :=
    ⨅ α : J, ⨅ X : rootSpace G T (-α.val), LinearMap.ker X.val.toLinearMap
  have p : hSpace T μ ≤ W := by
    refine le_iInf fun α => le_iInf fun X => ?_
    exact fun _ m => g.kill g.highest (j α.property).1 (h _ α.property) X.property m
  have s (β) (b : β ∈ nodes G D) : rootSpace G T (-β) ≤ preserving W := by
    intro Y y v m
    have kill (α) (a : α ∈ J) (X) (x : X ∈ rootSpace G T (-α)) : X v = 0 :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp m ⟨α,a⟩) ⟨X,x⟩
    by_cases q : β ∈ J
    · rw [kill _ q Y y]; exact Submodule.zero_mem _
    refine (Submodule.mem_iInf _).mpr fun α => (Submodule.mem_iInf _).mpr fun X => ?_
    have d : β ≠ α.val := fun e => q (e.symm ▸ α.property)
    have z := (nonpos g.toChamber b (j α.property) d).eq_of_not_lt
      (fun l => q (link _ α.property _ b l))
    have r := orthogonal_nodes g.toChamber (j α.property) b z X.property y
    change X.val (Y v) = 0
    rw [apply_br r,kill _ α.property _ X.property,map_zero,zero_add]
    rfl
  have e := simple_suffices g.toChamber g.highest p s
  rw [g.spans] at e
  obtain ⟨α,a⟩ := n
  obtain ⟨X,x,nx⟩ := mem_adjointWeights.mp (j a).1.2
  exact nx (ContinuousLinearMap.ext fun v =>
    (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (e (show v ∈ (⊤ : Submodule ℝ V) from trivial)) ⟨α,a⟩) ⟨X,x⟩)

theorem line_reduced (c : Chamber G D) (a : α ∈ positive G D) (l : Edge.multiplicity G α = 1) :
    Reduced G α := by
  intro t
  obtain ⟨Z,z,n⟩ := mem_adjointWeights.mp t
  obtain ⟨X,x,k⟩ := mem_adjointWeights.mp a.2
  have b := raised c x z
  rw [add_sub_cancel_right] at b
  have p := sharp_pos (ne_of_positive a)
  have f := raise_ne c x z k n (by rw [LinearMap.add_apply]; exact add_pos p p)
  apply Edge.line_nonzero x k l b f
  rw [← frob_br,br_eq X X,sub_self,map_zero,LinearMap.zero_apply]

end QINilpotent.PaperII.Parabolic

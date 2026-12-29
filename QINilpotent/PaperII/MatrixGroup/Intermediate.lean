module

public import QINilpotent.PaperII.MatrixGroup.Polar

/-! Subgroups containing the identity component. Relative closedness
and stability under polar decomposition are automatic. -/
@[expose] public section
namespace QINilpotent.PaperII.MatrixGroup
open Module Filter Topology Set Metric Variation Adapted
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

structure Intermediate (G H : Subgroup (V ≃ₗ[ℝ] V)) : Prop where
  lower : component G ≤ H
  upper : H ≤ G

variable {H : Subgroup (V ≃ₗ[ℝ] V)}

theorem Intermediate.self (G : Subgroup (V ≃ₗ[ℝ] V)) : Intermediate G G :=
  ⟨component_le G,le_rfl⟩

theorem Intermediate.includes (h : Intermediate G H) : principal G ⊆ operators H := by
  rw [← operators_component]
  exact Set.image_mono h.lower

theorem Intermediate.same (h : Intermediate G H) : principal H = principal G := by
  refine Subset.antisymm (principal_mono h.upper) ?_
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (principal_one G) h.includes

theorem Intermediate.polar (h : Intermediate G H) (p : PolarGroup G) : PolarGroup H := by
  intro a ha
  obtain ⟨X,s,e,m⟩ := p.powers (h.upper ha)
  exact ⟨X,s,e,fun t => h.includes (m t)⟩

theorem cancel_right (h : B ∈ operators G) (k : A * B ∈ operators G) : A ∈ operators G := by
  obtain ⟨b,hb,rfl⟩ := h
  have t := operators_mul k (mem_operators.mpr (G.inv_mem hb))
  rwa [mul_assoc,op_inv,mul_one] at t

theorem Intermediate.closed (h : Intermediate G H) (hg : ClosedGroup G) : ClosedGroup H := by
  intro A ha hd
  have a : A ∈ operators G := hg A (closure_mono (Set.image_mono h.upper) ha) hd
  obtain ⟨B,hB,hb⟩ := ((mem_closure_iff_frequently.mp ha).and_eventually (hg.local_right a)).exists
  obtain ⟨X,hX,rfl⟩ := hb ((show operators H ⊆ operators G from Set.image_mono h.upper) hB)
  exact cancel_right (h.includes (hg.exp_principal hX)) hB

theorem Intermediate.algebra (h : Intermediate G H) (hg : ClosedGroup G) : alg H = alg G := by
  apply le_antisymm
  · intro X hX
    exact mem_alg (fun t => principal_sub G (h.same ▸ (h.closed hg).line_principal hX t))
  · intro X hX
    exact mem_alg (fun t => h.includes (hg.line_principal hX t))

theorem Intermediate.orthogonal (h : Intermediate G H) : Intermediate (K G) (K H) := by
  constructor
  · intro a ha
    exact ⟨h.lower (principal_mono (K_le G) ha),(component_le _ ha).2⟩
  · exact fun _ ha => ⟨h.upper ha.1,ha.2⟩

end QINilpotent.PaperII.MatrixGroup

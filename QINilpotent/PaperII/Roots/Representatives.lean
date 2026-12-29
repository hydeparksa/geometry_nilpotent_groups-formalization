module

public import QINilpotent.PaperII.Roots.Transport

/-! The compact subgroup M*. We use preservation of the torus and
the raising space as closed defining equations. Chamber equivalence follows
by transporting roots. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

noncomputable def Mstar (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {a | a ∈ K G ∧ Keeps T (operator a) ∧ Keeps (raising G D) (operator a)}
  one_mem' := ⟨(K G).one_mem,by rw [op_one]; exact keeps_one T,
    by rw [op_one]; exact keeps_one (raising G D)⟩
  mul_mem' := by
    intro a b h k
    refine ⟨(K G).mul_mem h.1 k.1,?_,?_⟩
    · rw [op_mul]; exact Keeps.mul h.2.1 k.2.1
    · rw [op_mul]; exact Keeps.mul h.2.2 k.2.2
  inv_mem' := by
    intro a h
    have m := mem_operators.mpr (show a ∈ K G from h.1)
    refine ⟨(K G).inv_mem h.1,?_,?_⟩
    · rw [← h.1.2]
      exact Keeps.adjoint h.2.1 m
    · rw [← h.1.2]
      exact Keeps.adjoint h.2.2 m

theorem Mstar_le (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) : Mstar G D ≤ K G := fun _ h => h.1

theorem mem_Mstar : A ∈ operators (Mstar G D) ↔ Normalises G T A ∧ Keeps (raising G D) A := by
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨⟨mem_operators.mpr h.1,h.2.1⟩,h.2.2⟩
  · rintro ⟨⟨⟨a,h,rfl⟩,m⟩,k⟩
    exact ⟨a,⟨h,m,k⟩,rfl⟩

theorem compact_Mstar (hg : ClosedGroup G) (D : T) : IsCompact (operators (Mstar G D)) := by
  have e : operators (Mstar G D) = (operators (K G) ∩ {A | Keeps T A}) ∩
      {A | Keeps (raising G D) A} := by
    ext A
    rw [mem_Mstar]
    exact ⟨fun h => ⟨⟨h.1.orthogonal,h.1.keeps⟩,h.2⟩,fun h => ⟨⟨h.1.1,h.1.2⟩,h.2⟩⟩
  rw [e]
  exact (hg.compact.inter_right (closed_keeps T)).inter_right (closed_keeps _)

theorem adj_Mstar (a : A ∈ operators (Mstar G D)) : A† ∈ operators (Mstar G D) := by
  obtain ⟨n,k⟩ := mem_Mstar.mp a
  exact mem_Mstar.mpr ⟨n.adjoint,k.adjoint n.orthogonal⟩

theorem Torus.raising_sign (t : Torus G T) (x : X ∈ rootSpace G T α) (n : X ≠ 0)
    (a : X ∈ raising G D) : 0 < α D := by
  by_contra! h
  exact n (frob_zero (t.raising_orthogonal x h a))

theorem Normalises.positive (h : Normalises G T A) (t : Torus G T) (hg : ClosedGroup G)
    (k : Keeps (raising G D) A) (a : α ∈ roots G T) (u : 0 < α D) : 0 < h.twist α D := by
  obtain ⟨X,x,n⟩ := mem_adjointWeights.mp a.1
  apply t.raising_sign (h.root hg x) _ (k (mem_raising u x))
  exact fun e => n (rot_injective h.orthogonal (e.trans (map_zero _).symm))

theorem Normalises.sign (h : Normalises G T A) (t : Torus G T) (hg : ClosedGroup G)
    (k : Keeps (raising G D) A) (a : α ∈ roots G T) : 0 < h.twist α D ↔ 0 < α D := by
  refine ⟨fun v => ?_,h.positive t hg k a⟩
  have e := h.adjoint.positive t hg (k.adjoint h.orthogonal) (h.permutes hg a) v
  rwa [h.cancel_twist] at e

end QINilpotent.PaperII.Roots

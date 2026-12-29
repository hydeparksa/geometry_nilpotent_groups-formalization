module

public import QINilpotent.PaperII.Roots.Maximum

/-! Each orthogonal component has a chamber representative. Polar
factorisation transports this assertion to the full group and its
intermediate subgroups. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

theorem Torus.meets (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (a : A ∈ operators (K G)) :
    ∃ B ∈ operators (Mstar G D), B ∈ connectedComponentIn (operators (K G)) A := by
  obtain ⟨B,hB,e⟩ := t.representative hg p r a
  refine ⟨_,e,?_⟩
  have v := principal_map (continuous_id.mul_const A) (fun _ x => operators_mul x a) hB
  simpa only [id_eq,one_mul] using v

theorem Torus.compact_factors (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (a : A ∈ operators (K G)) :
    ∃ B ∈ principal (K G), ∃ C ∈ operators (Mstar G D), A = B*C := by
  obtain ⟨B,hB,e⟩ := t.representative hg p r a
  obtain ⟨b,_,rfl⟩ := principal_sub _ hB
  exact ⟨_,principal_inv hB,_,e,by rw [← mul_assoc,inv_op,one_mul]⟩

theorem Torus.factors (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (a : A ∈ operators G) :
    ∃ B ∈ principal G, ∃ C ∈ operators (Mstar G D), A = B*C := by
  obtain ⟨B,hB,C,hC,rfl⟩ := hg.factor p a
  obtain ⟨U,u,W,w,rfl⟩ := t.compact_factors hg p r hC
  exact ⟨_,principal_mul hB (principal_mono (K_le G) u),_,w,(mul_assoc _ _ _).symm⟩

theorem Torus.factor_intermediate {H : Subgroup (V ≃ₗ[ℝ] V)} (t : Torus G T)
    (hg : ClosedGroup G) (p : PolarGroup G) (r : Regular G D) (i : Intermediate G H)
    (a : A ∈ operators H) :
    ∃ B ∈ principal G, ∃ C ∈ operators (Mstar G D), C ∈ operators H ∧ A = B*C := by
  have f : operators H ⊆ operators G := Set.image_mono i.upper
  obtain ⟨B,b,C,c,rfl⟩ := t.factors hg p r (f a)
  exact ⟨B,b,C,c,cancel_left (i.includes b) a,rfl⟩

theorem Torus.red_norm (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G) (d : 0 < α D)
    (a : X ∈ rootSpace G T (-α)) (b : x ∈ hSpace T μ) (k : ∀ Y ∈ raising G D, Y x = 0) :
    br (X†) X = frob X X • (sharp T α).val ∧
    ‖X x‖^2 = frob X X * μ (sharp T α) * ‖x‖^2 := by
  have m := t.adj_root hg p a
  rw [neg_neg] at m
  exact ⟨t.root_commutator hg p a,t.root_norm hg p a b (k _ (mem_raising d m))⟩

end QINilpotent.PaperII.Roots

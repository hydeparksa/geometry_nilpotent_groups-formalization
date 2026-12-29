module

public import QINilpotent.PaperII.Roots.Conjugation

/-! The compact normaliser of the torus. Commutation of a regular
operator with its conjugate already forces normalisation. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

def Keeps (T : Submodule ℝ (V →L[ℝ] V)) (A : V →L[ℝ] V) : Prop :=
  ∀ ⦃X⦄, X ∈ T → rot A X ∈ T

theorem Keeps.mul (a : Keeps T A) (b : Keeps T B) : Keeps T (A*B) :=
  fun X x => by rw [rot_mul]; exact a (b x)

theorem keeps_one (T : Submodule ℝ (V →L[ℝ] V)) : Keeps T 1 :=
  fun X x => by rw [rot_one]; exact x

theorem Keeps.map_eq (h : Keeps T A) (a : A ∈ operators (K G)) : T.map (rot A) = T := by
  let e : (V →L[ℝ] V) ≃ₗ[ℝ] (V →L[ℝ] V) :=
    LinearEquiv.ofBijective (rot A) ⟨rot_injective a,fun X => ⟨_,cancel_rot a X⟩⟩
  apply Submodule.eq_of_le_of_finrank_le _ (e.finrank_map_eq T).ge
  exact Submodule.map_le_iff_le_comap.mpr fun _ x => h x

theorem Keeps.adjoint (h : Keeps T A) (a : A ∈ operators (K G)) : Keeps T (A†) := by
  intro X x
  rw [← h.map_eq a] at x
  obtain ⟨Y,y,rfl⟩ := x
  rwa [rot_cancel a]

theorem closed_keeps (T : Submodule ℝ (V →L[ℝ] V)) : IsClosed {A | Keeps T A} := by
  have e : {A | Keeps T A} = ⋂ X ∈ T, (fun A => rot A X) ⁻¹' (T : Set _) := by
    ext A
    simp only [mem_ofPred_eq,mem_iInter,mem_preimage,SetLike.mem_coe]
    exact ⟨fun h _ x => h x,fun h X => h X⟩
  rw [e]
  exact isClosed_iInter fun X => isClosed_iInter fun _ =>
    T.isClosed_of_finiteDimensional.preimage (rot_cont X)

structure Normalises (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) (A : V →L[ℝ] V) :
    Prop where
  orthogonal : A ∈ operators (K G)
  keeps : Keeps T A

theorem Normalises.adjoint (h : Normalises G T A) : Normalises G T (A†) :=
  ⟨adj_K h.orthogonal,h.keeps.adjoint h.orthogonal⟩

noncomputable def Normalises.onT (h : Normalises G T A) : T ≃ₗ[ℝ] T where
  toFun X := ⟨_,h.keeps X.property⟩
  invFun X := ⟨_,h.adjoint.keeps X.property⟩
  left_inv X := Subtype.ext (rot_cancel h.orthogonal X.val)
  right_inv X := Subtype.ext (cancel_rot h.orthogonal X.val)
  map_add' X Y := Subtype.ext (map_add (rot A) X.val Y.val)
  map_smul' r X := Subtype.ext (map_smul (rot A) r X.val)

theorem Normalises.onT_eq (h : Normalises G T A) (H : T) : (h.onT H).val = rot A H.val := rfl

theorem Torus.normalises (t : Torus G T) (hg : ClosedGroup G) (r : Regular G D)
    (a : A ∈ operators (K G)) (c : br D.val (rot A D.val) = 0) : Normalises G T A := by
  have d := t.symmetric_centraliser hg r (rot_alg hg a (t.le D.property))
    (by rw [rot_adj,t.sym D.property]) c
  have k : Keeps T (A†) := by
    intro X x
    apply t.symmetric_centraliser hg r (rot_alg hg (adj_K a) (t.le x))
    · rw [rot_adj,t.sym x]
    · apply rot_injective a
      rw [rot_br a,cancel_rot a,t.comm d x,map_zero]
  exact ⟨a,by simpa only [ContinuousLinearMap.adjoint_adjoint] using k.adjoint (adj_K a)⟩

end QINilpotent.PaperII.Roots

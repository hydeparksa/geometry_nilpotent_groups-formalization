module

public import QINilpotent.PaperII.RealLayers.Equivalence

/-! Relations descend without a choice of a real form on the Serre algebra. Lift simultaneous words to one complex layer and use injectivity there. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open OrthogonalModel PeriodicModel

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {D : Pair ℝ L} {P : Submodule ℝ L} {θ : D.P →ₗ[ℝ] M}
    {x y a b : L} {u v : M} {n m : ℕ}
open Serre
variable {K ι N W : Type*} [Field K] [Algebra ℝ K] [DecidableEq ι] {A : Datum ι} {o : ι}
    [LieRing N] [LieAlgebra K N] [LieAlgebra ℝ N] [IsScalarTower ℝ K N]
    [LieRing W] [LieAlgebra K W] [LieAlgebra ℝ W] [IsScalarTower ℝ K W]
    {s : Chevalley K A N} {f : Evaluation s} {C : Pair K N}
    {g : upper K A o →ₗ⁅K⁆ W} {i : L →ₗ⁅ℝ⁆ N} {j : M →ₗ⁅ℝ⁆ W}

def Agrees (θ : D.P →ₗ[ℝ] M) (f : Evaluation s) (g : upper K A o →ₗ⁅K⁆ W)
    (i : L →ₗ⁅ℝ⁆ N) (j : M →ₗ⁅ℝ⁆ W) : Prop :=
  ∀ x : D.P, ∃ z : upper K A o, z.val ∈ layer K A o 1 ∧ f.map z.val = i x.val ∧ g z = j (θ x)

theorem Agrees.lift (t : Agrees θ f g i j) {p : L × M} (h : p ∈ joint θ n) :
    ∃ z : upper K A o, z.val ∈ layer K A o ((n:ℤ)+1) ∧ f.map z.val = i p.1 ∧ g z = j p.2 := by
  induction n generalizing p with
  | zero =>
    obtain ⟨x,rfl⟩ := h
    exact t x
  | succ n ih =>
    rw [joint,words] at h
    induction h using Submodule.span_induction with
    | mem p b =>
      obtain ⟨_,⟨x,rfl⟩,y,m,rfl⟩ := b
      obtain ⟨z,k,e,q⟩ := t x
      obtain ⟨w,l,a,b⟩ := ih m
      refine ⟨⁅z,w⁆,?_,?_,?_⟩
      · rw [Nat.cast_succ,add_comm _ (1:ℤ)]
        exact layer_lie k l
      · change f.map ⁅z.val,w.val⁆ = i ⁅x.val,y.1⁆
        rw [f.map.map_lie,e,a,i.map_lie]
      change g ⁅z,w⁆ = j ⁅θ x,y.2⁆
      rw [g.map_lie,q,b,j.map_lie]
    | zero => exact ⟨0,Submodule.zero_mem _,(map_zero _).trans (map_zero i).symm,
        (map_zero g).trans (map_zero j).symm⟩
    | add x y _ _ h l =>
      obtain ⟨z,k,e,q⟩ := h
      obtain ⟨w,m,a,b⟩ := l
      exact ⟨z+w,Submodule.add_mem _ k m,(map_add f.map _ _).trans (by rw [e,a,← map_add]; rfl),
        (map_add g _ _).trans (by rw [q,b,← map_add]; rfl)⟩
    | smul r x _ h =>
      obtain ⟨z,k,e,q⟩ := h
      refine ⟨(algebraMap ℝ K r) • z,Submodule.smul_mem _ _ k,?_,?_⟩
      · change f.map ((algebraMap ℝ K r) • z.val) = i (r • x.1)
        rw [map_smul,e,algebraMap_smul,map_smul]
      change g ((algebraMap ℝ K r) • z) = j (r • x.2)
      rw [map_smul,q,algebraMap_smul,map_smul]

theorem Agrees.respects (t : Agrees θ f g i j) (e : Identification C f o)
    (k : Function.Injective j) : Respects θ := by
  intro n v b
  obtain ⟨z,m,a,l⟩ := t.lift b
  change f.map z.val = i 0 at a
  rw [map_zero] at a
  have p : 0 < (n:ℤ)+1 := by omega
  have zero : (⟨z.val,m⟩ : layer K A o ((n:ℤ)+1)) = 0 := by
    apply (e.layerEquiv _ p).injective
    apply Subtype.ext
    rw [e.applies,map_zero]
    exact a
  have y : z = 0 := Subtype.ext (congrArg (fun x : layer K A o ((n:ℤ)+1) => x.val) zero)
  apply k
  change g z = j v at l
  rw [← l,y,map_zero,map_zero]

end QINilpotent.PaperII.RealLayers

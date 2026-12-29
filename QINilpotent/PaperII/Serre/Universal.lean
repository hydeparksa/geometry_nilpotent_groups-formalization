module

public import QINilpotent.PaperII.Serre.Presentation

/-! The universal property of the positive presentation. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}

variable {v : ι → L}

theorem kill (K : Type*) [Field K] [LieAlgebra K L] (h : Satisfies A v) :
    ideal K A ≤ (FreeLieAlgebra.lift K v).ker := by
  apply LieSubmodule.lieSpan_le.mpr
  rintro _ ⟨i,j,k,rfl⟩
  rw [SetLike.mem_coe,LieHom.mem_ker,map_iter,FreeLieAlgebra.lift_of_apply,
    FreeLieAlgebra.lift_of_apply]
  exact h i j k

noncomputable def lift (K : Type*) [Field K] [LieAlgebra K L] (h : Satisfies A v) :
    Positive K A →ₗ⁅K⁆ L where
  toLinearMap := (ideal K A).toSubmodule.liftQ (FreeLieAlgebra.lift K v).toLinearMap (kill K h)
  map_lie' := by
    intro x y
    obtain ⟨a,rfl⟩ := (ideal K A).surjective_mkQ x
    obtain ⟨b,rfl⟩ := (ideal K A).surjective_mkQ y
    rw [← LieHom.map_lie]
    exact (FreeLieAlgebra.lift K v).map_lie a b

@[simp] theorem lift_gen (h : Satisfies A v) (i : ι) : lift K h (gen K A i) = v i :=
  FreeLieAlgebra.lift_of_apply (R := K) v i

theorem hom_ext {f g : Positive K A →ₗ⁅K⁆ L} (h : ∀ i, f (gen K A i) = g (gen K A i)) :
    f = g := by
  have e : f.comp (ideal K A).mkQ = g.comp (ideal K A).mkQ :=
    FreeLieAlgebra.hom_ext h
  apply LieHom.ext
  intro x
  obtain ⟨a,rfl⟩ := (ideal K A).surjective_mkQ x
  exact DFunLike.congr_fun e a

theorem generates (N : LieSubalgebra K (Positive K A)) (h : ∀ i, gen K A i ∈ N) :
    N = ⊤ := by
  let v : ι → N := fun i => ⟨_,h i⟩
  have f : Satisfies A v := by
    intro i j k
    apply (show Function.Injective N.incl from fun _ _ e => Subtype.ext e)
    rw [map_iter,map_zero]
    exact serre K A i j k
  have e : N.incl.comp (lift K f) = LieHom.id :=
    hom_ext (fun i => by rw [LieHom.comp_apply,lift_gen]; rfl)
  apply top_unique
  intro x _
  have g : (lift K f x).val = x := DFunLike.congr_fun e x
  exact g ▸ (lift K f x).property

theorem induction (P : Positive K A → Prop) (gen' : ∀ i, P (gen K A i))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ r : K, ∀ x, P x → P (r • x))
    (bracket : ∀ x y, P x → P y → P ⁅x,y⁆) (x : Positive K A) : P x := by
  let N : LieSubalgebra K (Positive K A) := {
    carrier := {x | P x}
    zero_mem' := zero
    add_mem' := fun hx hy => add _ _ hx hy
    smul_mem' := fun r _ hx => smul r _ hx
    lie_mem' := fun hx hy => bracket _ _ hx hy }
  have m : x ∈ N := (generates N gen').ge trivial
  exact m

end QINilpotent.PaperII.Serre

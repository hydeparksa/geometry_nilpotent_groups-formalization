module

public import QINilpotent.PaperII.SerreLayers.Induction

/-! The induction principle retains membership of the layer at each step. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable {o : ι} {p q : (ι → ℤ) → Prop}

theorem layer_induction (P : ℤ → Positive K A → Prop) (g : P 1 (gen K A o))
    (zero : ∀ a, P a 0) (add : ∀ a x y, P a x → P a y → P a (x+y))
    (smul : ∀ a, ∀ c : K, ∀ x, P a x → P a (c • x))
    (step : ∀ a, 0 < a → ∀ i : Node o, ∀ x ∈ layer K A o a, P a x → P a ⁅gen K A i.val,x⁆)
    (bracket : ∀ a b, 0 < a → 0 < b → ∀ x ∈ layer K A o a, ∀ y ∈ layer K A o b,
      P a x → P b y → P (a+b) ⁅x,y⁆) (p : 0 < a) (h : u ∈ layer K A o a) : P a u := by
  let N (a : ℤ) : Submodule K (Positive K A) := {
    carrier := {x | x ∈ layer K A o a ∧ P a x}
    zero_mem' := ⟨Submodule.zero_mem _,zero a⟩
    add_mem' := fun hx hy => ⟨Submodule.add_mem _ hx.1 hy.1,add a _ _ hx.2 hy.2⟩
    smul_mem' := fun t _ hx => ⟨Submodule.smul_mem _ t hx.1,smul a t _ hx.2⟩ }
  suffices layer K A o a ≤ N a from (this h).2
  exact layer_le_induction N ⟨layer_extra _ _ _,g⟩
    (fun _ q i x m => ⟨layer_step i m.1,step _ q i x m.1 m.2⟩)
    (fun _ _ q r x hx y hy => ⟨layer_lie hx.1 hy.1,bracket _ _ q r x hx.1 y hy.1 hx.2 hy.2⟩) p

theorem layer_zero_test (φ : Positive K A →ₗ[K] K) (p : 0 < a)
    (g : a = 1 → φ (gen K A o) = 0)
    (step : ∀ i : Node o, ∀ x ∈ layer K A o a, φ ⁅gen K A i.val,x⁆ = 0)
    (bracket : ∀ b c, 0 < b → 0 < c → b+c=a → ∀ x ∈ layer K A o b, ∀ y ∈ layer K A o c,
      φ ⁅x,y⁆ = 0) (h : u ∈ layer K A o a) : φ u = 0 := by
  refine layer_induction (fun b z => a = b → φ z = 0) g (fun _ _ => map_zero _) ?_ ?_ ?_ ?_ p h rfl
  · intro b x y hx hy e
    rw [map_add,hx e,hy e,add_zero]
  · intro b t x hx e
    rw [map_smul,hx e,smul_zero]
  · rintro b _ i x hx _ rfl
    exact step i x hx
  · intro b c hb hc x hx y hy _ _ e
    exact bracket b c hb hc e.symm x hx y hy

end QINilpotent.PaperII.Serre

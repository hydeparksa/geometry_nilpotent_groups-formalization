module

public import QINilpotent.PaperII.SymbolComplexSample.Basis

/-! The span of evaluation vectors at a fixed order is finite dimensional. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest FiniteType
open scoped TensorProduct

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
    {I J : Type*} {n : ℕ} {D : E →ₗ[ℝ] End ℂ M} {U : F →ₗ[ℝ] M}
    {ξ : Dual ℂ (Vec E)} {w : Dual ℂ (Vec F)} (f : Basis I ℂ (Vec E)) (g : Basis J ℂ (Vec F))

abbrev Words (I J : Type*) (n : ℕ) := List.Vector I n × J

noncomputable def sample (n : ℕ) (ξ : Dual ℂ (Vec E)) (w : Dual ℂ (Vec F))
    (p : Words I J n) : ℂ := (p.1.val.map (ξ ∘ f)).prod * w (g p.2)

noncomputable def table (D : E →ₗ[ℝ] End ℂ M) (U : F →ₗ[ℝ] M) (n : ℕ) :
    Submodule ℂ (Words I J n → ℂ) :=
  Submodule.span ℂ {a | ∃ ξ w, CharC D U ξ w ∧ sample f g n ξ w = a}

theorem sample_mem (h : CharC D U ξ w) (n : ℕ) : sample f g n ξ w ∈ table f g D U n :=
  Submodule.subset_span ⟨_,_,h,rfl⟩

theorem table_factor {a : Words I J n → ℂ} (h : a ∈ table f g D U n) :
    ∃ χ : Dual ℂ M, ∀ p : Words I J n,
      χ (word (fun i => extC D (f i)) p.1.val (extC U (g p.2))) = a p := by
  induction h using Submodule.span_induction with
  | mem b t =>
    obtain ⟨ξ,w,d,rfl⟩ := t
    obtain ⟨χ,e⟩ := d n
    exact ⟨χ,fun p => sample_of_real f g e p.1.val p.1.property p.2⟩
  | zero => exact ⟨0,fun _ => rfl⟩
  | add b c _ _ ib ic =>
    obtain ⟨χ,eb⟩ := ib
    obtain ⟨ψ,ec⟩ := ic
    exact ⟨χ+ψ,fun p => congrArg₂ (·+·) (eb p) (ec p)⟩
  | smul t b _ ih =>
    obtain ⟨χ,eb⟩ := ih
    exact ⟨t • χ,fun p => congrArg (t • ·) (eb p)⟩

theorem char_of_table (h : ∀ n : ℕ, sample f g n ξ w ∈ table f g D U n) : CharC D U ξ w := by
  intro n
  obtain ⟨χ,e⟩ := table_factor f g (h n)
  exact ⟨χ,real_of_sample f g (fun v hv j => e (⟨v,hv⟩,j))⟩

theorem CharC.scale (h : CharC D U ξ w) (a b : ℂ) : CharC D U (a • ξ) (b • w) :=
  Character.scale h _ _

end SymbolComplex

end QINilpotent.PaperII

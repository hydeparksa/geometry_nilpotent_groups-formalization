module

public import QINilpotent.PaperII.SymbolComplexVector.Subspace

/-! Simultaneous weights with real values on a chosen real form of the Cartan. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest
open scoped TensorProduct

variable {ι E F J : Type*}
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup J] [Module ℂ J]
    {A : ι → End ℂ E} {B : ι → End ℂ F}
    {σ₁ σ₂ θ κ μ ν δ : ι → ℝ} {x y : E} {w : Dual ℂ E}

def Eig (A : ι → End ℂ E) (σ₁ : ι → ℝ) (x : E) :=
  ∀ t, A t x = (σ₁ t : ℂ) • x

def RowEig (A : ι → End ℂ E) (σ₁ : ι → ℝ) (w : Dual ℂ E) :=
  ∀ t x, w (A t x) = (σ₁ t : ℂ) * w x

def Diagonal (A : ι → End ℂ E) :=
  Submodule.span ℂ {x | ∃ σ₁, Eig A σ₁ x} = ⊤

structure Spectrum (A : ι → End ℂ E) where
  basis : Basis (Fin (finrank ℂ E)) ℂ E
  wt : Fin (finrank ℂ E) → ι → ℝ
  eig : ∀ i, Eig A (wt i) (basis i)

theorem frame_of_span {S : Set E} (s : Submodule.span ℂ S = ⊤)
    (h : ∀ x ∈ S, ∃ σ₁, Eig A σ₁ x) : ∃ f : Spectrum A, ∀ i, f.basis i ∈ S := by
  classical
  obtain ⟨U,hu,eq,hi⟩ := exists_linearIndependent ℂ S
  have he : ⊤ ≤ Submodule.span ℂ (range (Subtype.val : U → E)) := by
    simpa using (eq.trans s).ge
  let b := Basis.mk hi he
  let : Finite U := hi.finite
  let : Fintype U := Fintype.ofFinite _
  let f := Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans (Fintype.card_fin _).symm)
  have a (k) : (b.reindex f) k ∈ S := by
    rw [Basis.reindex_apply,Basis.mk_apply]
    exact hu (f.symm k).property
  choose w t using fun j => h _ (a j)
  exact ⟨⟨b.reindex f,w,t⟩,a⟩

theorem Diagonal.frame (h : Diagonal A) : Nonempty (Spectrum A) :=
  ⟨(frame_of_span h fun _ t => t).choose⟩

omit [FiniteDimensional ℂ E] in
theorem Eig.same (a : Eig A σ₁ x) (b : Eig A σ₂ x) (h : x ≠ 0) : σ₁ = σ₂ := by
  funext t
  exact Complex.ofReal_injective (smul_left_injective ℂ h ((a t).symm.trans (b t)))

omit [FiniteDimensional ℂ E] in
theorem Eig.pair (a : Eig A σ₁ x) (b : RowEig A σ₂ w) (h : w x ≠ 0) : σ₁ = σ₂ := by
  funext t
  have v := b t x
  rw [a t,map_smul,smul_eq_mul] at v
  exact Complex.ofReal_injective (mul_right_cancel₀ h v)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem Eig.image (a : Eig A σ₁ x) (f : E →ₗ[ℂ] F)
    (m : ∀ t y, f (A t y) = B t (f y)) : Eig B σ₁ (f x) := by
  intro t
  rw [← m,a t,map_smul]

omit [FiniteDimensional ℂ E] in
theorem Spectrum.coord (f : Spectrum A) (j : Fin (finrank ℂ E)) :
    RowEig A (f.wt j) (f.basis.coord j) := by
  intro t
  have h : (f.basis.coord j).comp (A t) = (f.wt j t : ℂ) • f.basis.coord j := by
    apply f.basis.ext
    intro k
    rw [LinearMap.comp_apply,f.eig k t,map_smul,LinearMap.smul_apply]
    by_cases v : j = k
    · rw [v]
    simp [v]
  exact LinearMap.congr_fun h

end SymbolComplex

end QINilpotent.PaperII

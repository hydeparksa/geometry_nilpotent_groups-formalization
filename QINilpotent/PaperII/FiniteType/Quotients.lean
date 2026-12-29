module

public import QINilpotent.PaperII.FiniteType.Generation
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Paper II §2, red:module. Generation, weights and the obstruction
to scalar characters descend to a homogeneous invariant quotient. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Every joint eigenfunctional has character zero. We impose no
condition on the dimension of the space at the zero character. -/
def onlyZero (X : ι → End ℂ M) : Prop :=
  ∀ c : ι → ℂ, ∀ f : Dual ℂ M, f ≠ 0 →
    (∀ i x, f (X i x) = c i * f x) → ∀ i, c i = 0

variable {X : ι → End ℂ M} {N : Submodule ℂ M} {p : Weights M}

def Stable.quotient (h : Stable X N) (i : ι) : End ℂ (M ⧸ N) :=
  N.mapQ N (X i) (fun x hx => h i x hx)

theorem Stable.on_mk (h : Stable X N) (i : ι) (x : M) :
    h.quotient i (N.mkQ x) = N.mkQ (X i x) := rfl

theorem generated.quotient (gen : generated X) (h : Stable X N) : generated h.quotient := by
  obtain ⟨s,hs,g⟩ := gen
  refine ⟨N.mkQ '' s,hs.image N.mkQ,?_⟩
  intro U sub stable
  have full : U.comap N.mkQ = ⊤ := g _
    (fun x hx => sub (Set.mem_image_of_mem _ hx)) (fun i x hx => stable i (N.mkQ x) hx)
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  exact (show x ∈ U.comap N.mkQ by rw [full]; exact Submodule.mem_top)

theorem onlyZero.quotient (test : onlyZero X) (h : Stable X N) : onlyZero h.quotient := by
  intro c f ne eig
  apply test c (f.comp N.mkQ)
  · intro eq
    apply ne
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    exact LinearMap.congr_fun eq x
  · exact fun i x => eig i (N.mkQ x)

theorem onlyZero.scalar (test : onlyZero X) : scalarTest X X := by
  intro N hn _ _ c hc
  have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hn
  obtain ⟨x,hx⟩ := exists_ne (0 : M ⧸ N)
  obtain ⟨v,rfl⟩ := N.mkQ_surjective x
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  apply test c (f.comp N.mkQ)
  · exact fun eq => hf (LinearMap.congr_fun eq v)
  · intro i x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hc,map_smul,smul_eq_mul]

def Weights.quotient (p : Weights M) (h : Stable p.part N) : Weights (M ⧸ N) where
  part := h.quotient
  decompose := by
    intro y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    obtain ⟨d,hd,sum⟩ := p.decompose x
    refine ⟨d,fun n hn => ?_,?_⟩
    · rw [h.on_mk,hd n hn,map_zero]
    · simp only [h.on_mk,← map_sum,sum]

theorem Weights.raises_quotient (h : Stable p.part N) (s : Stable X N)
    (hx : ∀ i, p.raises 1 (X i)) (i : ι) :
    (p.quotient h).raises 1 (s.quotient i) := by
  intro n y
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  change N.mkQ (p.part n (X i x)) = if 1 ≤ n then N.mkQ (X i (p.part (n-1) x)) else 0
  rw [hx i]
  split <;> simp

end QINilpotent.PaperII.FiniteType

module

public import QINilpotent.PaperI.AmbientCone.Preimages

/-! The ambient limit exists simultaneously for all moving inputs and is a based bilipschitz bijection. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {I : Type*} {l : Ultrafilter I} {t : I → ℝ} (ht : Tendsto t (l : Filter I) (𝓝[>] 0))
    {u v : I → G} {x y : L}
variable {P}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m}
    {Q : Split D} {a b : I → H} {z w : M} {A J R : ℝ≥0}
variable {f : I → G → H} (hf : ∀ j, Comparison P Q A J R (f j))

structure Cone (P : Split C) (Q : Split D) (l : Filter I) (t : I → ℝ)
    (f : I → G → H) (A J : ℝ≥0) (B : L ≃ M) : Prop where
  map : ∀ ⦃u x⦄, Views P l t u x → Views Q l t (fun j => f j (u j)) (B x)
  based : B 0 = 0
  upper : ∀ x y, between Q (B x) (B y) ≤ A * between P x y
  lower : ∀ x y, between P x y ≤ J * between Q (B x) (B y)

include ht hf

theorem limit_exists : ∃ B, Cone P Q l t f A J B := by
  choose B hB using fun x => image_exists ht hf (views_arg ht P x)
  have he {u : I → G} {x : L} (h : Views P l t u x) :
      Views Q l t (fun j => f j (u j)) (B x) := by
    obtain ⟨z,hz⟩ := image_exists ht hf h
    have hh := displacement_le (A := A) ht h (views_arg ht P x) hz (hB x)
      (fun j => (hf j).upper _ _)
    have h₀ : between P x x = 0 := by rw [between,P.prod_neg,gauge_zero]
    rw [h₀,mul_zero] at hh
    rwa [← between_zero Q (le_antisymm hh (gauge_nonneg _ _))]
  have lo (x y : L) : between P x y ≤ J * between Q (B x) (B y) :=
    displacement_le ht (hB x) (hB y) (views_arg ht P x) (views_arg ht P y)
      (fun j => (hf j).lower _ _)
  have inj : Function.Injective B := by
    intro x y h
    have hh := lo x y
    have hh' : between Q (B y) (B y) = 0 := by rw [between,Q.prod_neg,gauge_zero]
    rw [h,hh',mul_zero] at hh
    exact between_zero P (le_antisymm hh (gauge_nonneg _ _))
  have onto : Function.Surjective B := by
    intro z
    obtain ⟨u,x,hx,hz⟩ := preimage_exists ht hf z
    exact ⟨x,(he hx).unique hz⟩
  refine ⟨Equiv.ofBijective B ⟨inj,onto⟩,fun _ _ h => he h,?_,?_,lo⟩
  · have hh := he (views_one P l t)
    simp only [fun j => (hf j).based] at hh
    exact hh.unique (views_one Q l t)
  · intro x y
    exact displacement_le ht (views_arg ht P x) (views_arg ht P y)
      (hB x) (hB y) (fun j => (hf j).upper _ _)

end QINilpotent.PaperI.Geometry

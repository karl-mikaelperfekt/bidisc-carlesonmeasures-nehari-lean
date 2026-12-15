import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Carleson embeddings, weak factorisation and Hankel forms

Formal statements for carleson_hankel_v34.tex, dated 13 December 2026.
Lean 4.19.0 and Mathlib v4.19.0. All the proofs are in this file.

Search for the following declarations. Their types and axiom lists are
also printed at the end of the file.

* Theorem 1.1           V34.main_embedding
* Nehari                Bidisc.Merged.nehari_projection
* Product BMO           Bidisc.Merged.hankel_not_bmo
* Weak factorisation    V34.weak_factorization
* Theorem 1.2           V34.dyadic_family
* Lemma 3.1             Bidisc.Merged.strip_limsup
* Lemma 3.2             Bidisc.Merged.boundary_square
* Lemma 4.1             Quilt.selected_pack and Quilt.selected_union
* Lemma 4.2             Bidisc.Sampling.tree_estimate

The analytic models use normalized Haar measure on two circles. Review.hardy
uses radial means. Bidisc.Analytic.H2sub uses the closed span of analytic
monomials. See Review.two and Review.agreement for its Cauchy evaluation.
The two tree proofs use a direct transfer from an ordered square estimate.
The mixed gradient proof uses signed sums of reproducing kernels.
-/


/-! ## BidiscCheck -/

/-! Weak factorization and compact embeddings on the bidisc.
Lean and Mathlib v4.19.0. The review statements include
Review.statement (Fourier closure) and Review.joint (both witnesses and the open set estimate).
Review.theorem_one includes compactness for all real p ≥ 2 and the weak product inclusions. -/

/-! A finite weighted square estimate for a sequence starting at zero.
    The differences may be replaced by any upper bounds on the increases. -/
namespace Bidisc
open Finset

private theorem step (t x y z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (h : (t + 1) * z ≤ t * y + x) :
    z^2 + 2 * (t+1) * z^2 ≤ 4 * x^2 + 2*t*y^2 := by
  nlinarith only [mul_le_mul_of_nonneg_right h hz, sq_nonneg (2*x-z),
    mul_nonneg ht (sq_nonneg (y-z))]

/-- Hardy's inequality in a form that also handles damped partial sums. -/
theorem weighted (b d : ℕ → ℝ) (hb : b 0 = 0) (hn : ∀ k, 0 ≤ b k)
    (hd : ∀ k, b (k+1) ≤ b k + d k) (m : ℕ) :
    ∑ k ∈ range m, (b (k+1) / ((k:ℝ)+1))^2 ≤
      4 * ∑ k ∈ range m, (d k)^2 := by
  let y (k : ℕ) := b k / (k:ℝ)
  have hy (k : ℕ) : (k:ℝ) * y k = b k := by
    by_cases h : k = 0
    · simp [h, hb]
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)
  have claim (j : ℕ) :
      ∑ k ∈ range j, (y (k+1))^2 + 2*(j:ℝ)*(y j)^2 ≤
        4 * ∑ k ∈ range j, (d k)^2 := by
    induction j with
    | zero => simp
    | succ k ih =>
      have hz : 0 ≤ y (k+1) := div_nonneg (hn _) (by positivity)
      have hs : ((k:ℝ)+1) * y (k+1) ≤ (k:ℝ) * y k + d k := by
        rw [← Nat.cast_succ, hy, hy]
        exact hd k
      have hh := step k (d k) (y k) (y (k+1)) (Nat.cast_nonneg _) hz hs
      rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
      linarith
  have H := le_trans (le_add_of_nonneg_right (by positivity :
      0 ≤ 2*(m:ℝ)*(y m)^2)) (claim m)
  simpa only [y, Nat.cast_succ] using H

end Bidisc

/-! The last factor in Section 4. We work in a complex inner product space.
For application to the disc take U to be multiplication by β(z^M), e a = z^a.
The hypothesis on the low coefficients follows from β(z^M) - r ∈ z^M H^∞.
The argument below needs no Fourier or integration API. -/
namespace Bidisc
open Finset
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} (U : E →ₗᵢ[ℂ] E) (e : ι → E) (r : ℝ)

/-- The s-th power of the multiplier applied to a basis vector. -/
def orbit (s : ℕ) (a : ι) : E := U^[s] (e a)

theorem orbit_succ (s : ℕ) (a : ι) :
    orbit U e (s+1) a = U (orbit U e s a) :=
  Function.iterate_succ_apply' _ _ _

def difference (s : ℕ) (a : ι) : E :=
  orbit U e (s+1) a - (r:ℂ) • orbit U e s a

theorem difference_succ (s : ℕ) (a : ι) :
    difference U e r (s+1) a = U (difference U e r s a) := by
  simp only [difference, map_sub, map_smul]
  rw [orbit_succ U e (s+1), orbit_succ U e s]

variable (low : ∀ a x, ⟪e a, U x⟫_ℂ = (r:ℂ) * ⟪e a,x⟫_ℂ)
include low

private theorem perp (a b : ι) (s : ℕ) :
    ⟪e a, difference U e r s b⟫_ℂ = 0 := by
  rw [difference, orbit_succ, inner_sub_right, inner_smul_right, low, sub_self]

private theorem earlier (a b : ι) (s t : ℕ) (h : s < t) :
    ⟪difference U e r s a, difference U e r t b⟫_ℂ = 0 := by
  induction s generalizing t with
  | zero =>
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ t =>
      rw [difference, orbit_succ, inner_sub_left, inner_smul_left]
      change ⟪U (e a), difference U e r (t+1) b⟫_ℂ -
        _ * ⟪e a, difference U e r (t+1) b⟫_ℂ = 0
      rw [perp U e r low, difference_succ, U.inner_map_map, perp U e r low, mul_zero, sub_zero]
  | succ s ih =>
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ t =>
      rw [difference_succ, difference_succ U e r t, U.inner_map_map]
      exact ih t (Nat.lt_of_succ_lt_succ h)

private theorem same (a b : ι) (s : ℕ) :
    ⟪difference U e r s a, difference U e r s b⟫_ℂ =
      (1 - (r:ℂ)^2) * ⟪e a,e b⟫_ℂ := by
  induction s with
  | zero =>
    rw [difference, inner_sub_left, inner_smul_left]
    change ⟪U (e a), difference U e r 0 b⟫_ℂ -
      _ * ⟪e a, difference U e r 0 b⟫_ℂ = _
    rw [perp U e r low, mul_zero, sub_zero]
    change ⟪U (e a), U (e b) - (r:ℂ) • e b⟫_ℂ = _
    rw [inner_sub_right, U.inner_map_map, inner_smul_right,
        ← inner_conj_symm (U (e a)) (e b), low, map_mul, Complex.conj_ofReal, inner_conj_symm]
    ring
  | succ s ih =>
    simp only [difference_succ, U.inner_map_map, ih]

theorem differences_orthonormal (he : Orthonormal ℂ e) (hr : 0 < 1-r^2) :
    Orthonormal ℂ (fun p : ι × ℕ =>
      ((Real.sqrt (1-r^2) : ℂ)⁻¹) • difference U e r p.2 p.1) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨a,s⟩ ⟨b,t⟩
  simp only [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    Prod.mk.injEq]
  rcases lt_trichotomy s t with h|h|h
  · rw [earlier U e r low a b s t h]
    simp [h.ne]
  · subst t
    rw [same U e r low, orthonormal_iff_ite.mp he]
    by_cases hab : a = b
    · have hq : (Real.sqrt (1-r^2) : ℂ)^2 = 1 - (r:ℂ)^2 := by
        exact_mod_cast Real.sq_sqrt hr.le
      have hne : (Real.sqrt (1-r^2) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
      simp only [hab, and_self, if_true, mul_one, ← hq]
      field_simp
      ring
    · simp [hab]
  · rw [inner_eq_zero_symm.mp (earlier U e r low b a t s h)]
    simp [h.ne']

end Bidisc

namespace Bidisc
open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} (U : E →ₗᵢ[ℂ] E) (e : ι → E) (r : ℝ) (h : E)

private theorem one_column (a : ι) (m : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hh : ⟪e a,h⟫_ℂ = 0) :
    ∑ k ∈ range m, (‖⟪orbit U e (k+1) a,h⟫_ℂ‖ / ((k:ℝ)+1))^2 ≤
      4 * ∑ k ∈ range m, ‖⟪difference U e r k a,h⟫_ℂ‖^2 := by
  apply weighted (fun k => ‖⟪orbit U e k a,h⟫_ℂ‖)
  · change ‖⟪e a,h⟫_ℂ‖ = 0
    rw [hh, norm_zero]
  · intro k; exact norm_nonneg _
  · intro k
    rw [difference, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    have ht := norm_sub_norm_le ⟪orbit U e (k+1) a,h⟫_ℂ
      ((r:ℂ) * ⟪orbit U e k a,h⟫_ℂ)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at ht
    linarith [mul_le_mul_of_nonneg_right hr' (norm_nonneg ⟪orbit U e k a,h⟫_ℂ)]

/-- Squared projection norm in orthonormal coordinates. -/
noncomputable def energy [Fintype ι] (s : ℕ) : ℝ :=
  ∑ a, ‖⟪orbit U e s a,h⟫_ℂ‖^2

variable [Fintype ι]

theorem last_factor (he : Orthonormal ℂ e)
    (low : ∀ a x, ⟪e a, U x⟫_ℂ = (r:ℂ) * ⟪e a,x⟫_ℂ)
    (hh : ∀ a, ⟪e a,h⟫_ℂ = 0) (hr : 0 ≤ r) (hr' : r < 1) (m : ℕ) :
    ∑ k ∈ range m, energy U e h (k+1) / ((k:ℝ)+1)^2 ≤
      4 * (1-r^2) * ‖h‖^2 := by
  classical
  have hp : 0 < 1-r^2 := by nlinarith
  have ho := differences_orthonormal U e r low he hp
  have H := ho.sum_inner_products_le (s := univ ×ˢ range m) h
  rw [sum_product] at H
  simp only [inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt hp.le, ← mul_sum] at H
  have HB := (inv_mul_le_iff₀ hp).mp H
  simp only [energy, sum_div]
  rw [sum_comm]
  calc
    _ ≤ ∑ a, 4 * ∑ k ∈ range m, ‖⟪difference U e r k a,h⟫_ℂ‖^2 := by
      apply sum_le_sum
      intro a _
      simpa only [div_pow] using one_column U e r h a m hr hr'.le (hh a)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left HB (by norm_num)

/-- The precise constant in Section 4, for r = exp(-1/n).
The number m of summands is arbitrary and can be set to n-1. -/
theorem square_eight (n m : ℕ) (hn : 0 < n) (he : Orthonormal ℂ e)
    (low : ∀ a x, ⟪e a, U x⟫_ℂ = (Real.exp (-1 / (n:ℝ)):ℂ) * ⟪e a,x⟫_ℂ)
    (hh : ∀ a, ⟪e a,h⟫_ℂ = 0) :
    ∑ k ∈ range m, (n:ℝ) / ((k:ℝ)+1)^2 * energy U e h (k+1) ≤ 8 * ‖h‖^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let t : ℝ := -1 / (n:ℝ)
  have ht : t < 0 := div_neg_of_neg_of_pos (by norm_num) hn'
  have hr := Real.exp_lt_one_iff.mpr ht
  have H := last_factor U e (Real.exp t) h he low hh (Real.exp_pos _).le hr m
  have hs : (n:ℝ) * (1 - Real.exp t ^ 2) ≤ 2 := by
    have H₁ := Real.add_one_le_exp (t+t)
    rw [Real.exp_add] at H₁
    have H₂ : (n:ℝ)*t = -1 := mul_div_cancel₀ _ hn'.ne'
    nlinarith only [H₂, mul_le_mul_of_nonneg_left H₁ hn'.le]
  calc
    _ = (n:ℝ) * ∑ k ∈ range m, energy U e h (k+1) / ((k:ℝ)+1)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left H hn'.le)
      nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖h‖)]

end Bidisc

/-! The operator β(V), β(z)=(r+z)/(1+rz), for any isometric shift V.
No spectral theorem is required. -/
namespace Bidisc
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Existence and isometry of the Blaschke transform from its defining identity. -/
theorem transform (V : E →ₗᵢ[ℂ] E) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ x, U x - (r:ℂ) • x = V (x - (r:ℂ) • U x) := by
  let S := V.toContinuousLinearMap
  have hn : ‖-((r:ℂ) • S)‖ < 1 := by
    rw [norm_neg]
    apply lt_of_le_of_lt (norm_smul_le (r:ℂ) S)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr V.norm_toContinuousLinearMap_le) hr'
  obtain ⟨D,hD⟩ := isUnit_one_sub_of_norm_lt_one hn
  let T : E →L[ℂ] E := (↑(D⁻¹) : E →L[ℂ] E) * ((r:ℂ) • 1 + S)
  have heq : (1 + (r:ℂ) • S) * T = (r:ℂ) • 1 + S := by
    rw [sub_neg_eq_add] at hD
    unfold T
    rw [← hD, ← mul_assoc, D.mul_inv, one_mul]
  have hid (x : E) : T x - (r:ℂ) • x = V (x - (r:ℂ) • T x) := by
    have H := congrArg (fun A : E →L[ℂ] E => A x) heq
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply] at H
    rw [map_sub, map_smul]
    change T x - (r:ℂ) • x = S x - (r:ℂ) • S (T x)
    exact sub_eq_sub_iff_add_eq_add.mpr (H.trans (add_comm _ _))
  have hi (x y : E) : ⟪T x,T y⟫_ℂ = ⟪x,y⟫_ℂ := by
    have H : ⟪T x - (r:ℂ) • x, T y - (r:ℂ) • y⟫_ℂ =
        ⟪x - (r:ℂ) • T x, y - (r:ℂ) • T y⟫_ℂ := by
      rw [hid, hid, V.inner_map_map]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal] at H
    have hn' : 1 - (r:ℂ)^2 ≠ 0 := by
      exact_mod_cast (show (0:ℝ) < 1 - r^2 by nlinarith).ne'
    apply mul_left_cancel₀ hn'
    calc
      _ = ⟪T x,T y⟫_ℂ - (r:ℂ) * ⟪x,T y⟫_ℂ - (r:ℂ) * (⟪T x,y⟫_ℂ - (r:ℂ) * ⟪x,y⟫_ℂ)
           + (r:ℂ) * ⟪T x,y⟫_ℂ + (r:ℂ) * ⟪x,T y⟫_ℂ -
           (r:ℂ)^2 * (⟪x,y⟫_ℂ + ⟪T x,T y⟫_ℂ) := by ring
      _ = _ := by rw [H]; ring
  exact ⟨T.toLinearMap.isometryOfInner hi, hid⟩

/-- Last-factor estimate, now with just the shift and its wandering vectors as input. -/
theorem shift_square {ι : Type*} [Fintype ι] (V : E →ₗᵢ[ℂ] E)
    (e : ι → E) (he : Orthonormal ℂ e) (zero : ∀ a x, ⟪e a,V x⟫_ℂ = 0)
    (n : ℕ) (hn : 0 < n) :
    let r := Real.exp (-1 / (n:ℝ))
    ∃ U : E →ₗᵢ[ℂ] E, (∀ x, U x - (r:ℂ) • x = V (x - (r:ℂ) • U x)) ∧
      ∀ (h : E), (∀ a, ⟪e a,h⟫_ℂ = 0) → ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (n:ℝ) / ((k:ℝ)+1)^2 * energy U e h (k+1) ≤ 8 * ‖h‖^2 := by
  intro r
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  obtain ⟨U,hU⟩ := transform V r (Real.exp_pos _).le hr
  refine ⟨U,hU,?_⟩
  intro h hh m
  apply square_eight U e h n m hn he _ hh
  intro a x
  have H := congrArg (fun y => ⟪e a,y⟫_ℂ) (hU x)
  dsimp only at H
  rw [inner_sub_right, inner_smul_right, zero] at H
  exact sub_eq_zero.mp H

end Bidisc

/-! Quantitative approximation step for equation (11). The hypothesis says
that the subspace generated by Bᵢ^s times the short polynomials lies within
relative distance 1/n of the one generated by γ^s times the longer polynomials.
This is the input obtained by Taylor approximation in the manuscript. -/
namespace Bidisc
open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def proj (v : ι → E) (x : E) := ∑ a, ⟪v a,x⟫_ℂ • v a

theorem proj_pair {v : ι → E} (hv : Orthonormal ℂ v) (x : E)
    {y : E} (hy : y ∈ Submodule.span ℂ (Set.range v)) :
    ⟪y,x⟫_ℂ = ⟪y,proj v x⟫_ℂ := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact (hv.inner_right_fintype (fun a => ⟪v a,x⟫_ℂ) i).symm
  | zero => simp
  | add y z _ _ h1 h2 => rw [inner_add_left, h1, h2, inner_add_left]
  | smul a y _ ih => rw [inner_smul_left, ih, inner_smul_left]

theorem proj_mem (v : ι → E) (x : E) :
    proj v x ∈ Submodule.span ℂ (Set.range v) :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))

theorem proj_energy {v : ι → E} (hv : Orthonormal ℂ v) (x : E) :
    ‖proj v x‖^2 = ∑ a, ‖⟪v a,x⟫_ℂ‖^2 := by
  apply Complex.ofReal_injective
  erw [Complex.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (proj v x), proj, hv.inner_sum,
      Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem proj_bound {v : ι → E} {w : κ → E}
    (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) (x : E)
    {δ : ℝ} (hd' : δ ≤ 1)
    (approx : ∀ y ∈ Submodule.span ℂ (Set.range w),
      ∃ z ∈ Submodule.span ℂ (Set.range v), ‖y-z‖ ≤ δ * ‖y‖) :
    ‖proj w x‖^2 ≤ 8 * ‖proj v x‖^2 + 2 * (δ * ‖x‖)^2 := by
  let y := proj w x
  obtain ⟨z,hz,hclose⟩ := approx y (proj_mem w x)
  have hz' : ‖z‖ ≤ 2 * ‖y‖ := by
    have H := norm_sub_norm_le z y
    rw [norm_sub_rev] at H
    linarith [mul_le_of_le_one_left (norm_nonneg y) hd']
  have heq : ⟪y,x⟫_ℂ = ⟪y-z,x⟫_ℂ + ⟪z,proj v x⟫_ℂ := by
    rw [← proj_pair hv x hz, inner_sub_left, sub_add_cancel]
  have H : ‖y‖^2 ≤ ‖y‖ * (δ * ‖x‖ + 2 * ‖proj v x‖) := by
    calc
      _ = ‖⟪y,x⟫_ℂ‖ := by
        rw [proj_pair hw x (proj_mem w x), inner_self_eq_norm_sq_to_K,
          norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      _ ≤ ‖y-z‖ * ‖x‖ + ‖z‖ * ‖proj v x‖ := by
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ δ * ‖y‖ * ‖x‖ + 2 * ‖y‖ * ‖proj v x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hclose (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hz' (norm_nonneg _))
      _ = _ := by ring
  change ‖y‖^2 ≤ _
  nlinarith only [H, sq_nonneg (‖y‖ - (δ * ‖x‖ + 2 * ‖proj v x‖)),
    sq_nonneg (δ * ‖x‖ - 2 * ‖proj v x‖)]

omit [Fintype ι] in
theorem orbit_ortho (U : E →ₗᵢ[ℂ] E) (e : ι → E) (he : Orthonormal ℂ e) (s : ℕ) :
    Orthonormal ℂ (orbit U e s) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  induction s with
  | zero => exact orthonormal_iff_ite.mp he a b
  | succ s ih => rw [orbit_succ, orbit_succ, U.inner_map_map, ih]

/-- Equation (11) in terms of subspaces. Set w s j = Bᵢ^s z^j and
e a = z^a. Only the displayed approximation and coefficient assumptions
are used. In particular there is no constant depending on either dimension. -/
theorem eq11 (U : E →ₗᵢ[ℂ] E) (e : ι → E) (w : ℕ → κ → E) (h : E)
    (n : ℕ) (hn : 0 < n) (he : Orthonormal ℂ e)
    (low : ∀ a x, ⟪e a, U x⟫_ℂ = (Real.exp (-1 / (n:ℝ)):ℂ) * ⟪e a,x⟫_ℂ)
    (hh : ∀ a, ⟪e a,h⟫_ℂ = 0)
    (hw : ∀ s, Orthonormal ℂ (w s))
    (approx : ∀ s : ℕ, 1 ≤ s → s < n →
      ∀ y ∈ Submodule.span ℂ (Set.range (w s)),
        ∃ z ∈ Submodule.span ℂ (Set.range (orbit U e s)), ‖y-z‖ ≤ (1/(n:ℝ))*‖y‖) :
    ∑ k ∈ range (n-1), (n:ℝ) / ((k:ℝ)+1)^2 * (∑ j, ‖⟪w (k+1) j,h⟫_ℂ‖^2)
      ≤ 66 * ‖h‖^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : 1/(n:ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn'.le
  let a (k : ℕ) := (n:ℝ) / ((k:ℝ)+1)^2
  have h8 : ∑ k ∈ range (n-1), a k * energy U e h (k+1) ≤ 8 * ‖h‖^2 :=
    square_eight U e h n (n-1) hn he low hh
  let err := 2 * ‖h‖^2 / (n:ℝ)
  have he' : (↑(n-1 : ℕ) : ℝ) * err ≤ 2 * ‖h‖^2 := by
    calc
      _ ≤ (n:ℝ) * err := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le n 1)) (by unfold err; positivity)
      _ = _ := mul_div_cancel₀ _ hn'.ne'
  calc
    _ ≤ ∑ k ∈ range (n-1), (8 * (a k * energy U e h (k+1)) + err) := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      have ho := orbit_ortho U e he (k+1)
      have hp := proj_bound ho (hw (k+1)) h h1 (approx (k+1) (by omega) (by omega))
      rw [proj_energy ho, proj_energy (hw (k+1))] at hp
      have ha : a k ≤ n := div_le_self hn'.le (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have herr : a k * (2 * (1/(n:ℝ) * ‖h‖)^2) ≤ err := by
        apply le_trans (mul_le_mul_of_nonneg_right ha (by positivity))
        unfold err
        apply le_of_eq
        field_simp
        ring
      apply le_trans (mul_le_mul_of_nonneg_left hp (by positivity))
      change a k * (8 * energy U e h (k+1) + _) ≤ _
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      linarith

end Bidisc

/-! The row and column summation for opposite orders. The diagonal
distance d runs over distinct nonnegative integers. The coefficient below
uses the majorant 1/n for the Fejér coefficient c_s. -/
namespace Bidisc
open Finset

private theorem geometric (q : ℝ) (hq : 0 ≤ q) (hl : q ≤ 1) (m : ℕ) :
    (1-q)^2 * (∑ d ∈ range m, ((d:ℝ)+1)*q^d) ≤ 1 := by
  let u (d : ℕ) := (1 + (d:ℝ)*(1-q))*q^d
  calc
    _ = ∑ d ∈ range m, (u d - u (d+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      unfold u
      rw [Nat.cast_succ, pow_succ]
      ring
    _ = u 0 - u m := sum_range_sub' u m
    _ ≤ _ := by
      have h : 0 ≤ 1-q := sub_nonneg.mpr hl
      have hu : 0 ≤ u m := by unfold u; positivity
      have hu0 : u 0 = 1 := by simp [u]
      linarith

theorem exp_gap (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) := by
  have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at H
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  nlinarith only [H, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h)]

theorem row_majorant (n s m : ℕ) (hs : 0 < s) (hs' : s ≤ n) :
    (∑ d ∈ range m, ((d:ℝ)+1) * Real.exp (-(s:ℝ)/n)^d) / n ≤
      4 * ((n:ℝ) / (s:ℝ)^2) := by
  have hn : 0 < n := lt_of_lt_of_le hs hs'
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let q := Real.exp (-(s:ℝ)/n)
  have hg : (s:ℝ)/n/2 ≤ 1-q := by
    unfold q
    rw [neg_div]
    exact exp_gap _ (by positivity) ((div_le_iff₀ hn').mpr (by simpa using
      (show (s:ℝ) ≤ n by exact_mod_cast hs')))
  have hq : q ≤ 1 := sub_nonneg.mp (le_trans (by positivity) hg)
  let A := ∑ d ∈ range m, ((d:ℝ)+1) * q^d
  have qpos : 0 < q := Real.exp_pos _
  have hA : 0 ≤ A := by unfold A; positivity
  have h : ((s:ℝ)/n/2)^2 * A ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2) hA).trans
      (geometric q qpos.le hq m)
  change A / n ≤ _
  field_simp at h ⊢
  rw [div_le_iff₀ (by positivity), one_mul] at h
  rw [div_le_div_iff₀ hn' (by positivity)]
  nlinarith only [h]

noncomputable def coeff (n s i j : ℕ) : ℝ :=
  if i+j ≤ n+1 then
    let d := n+1-(i+j)
    ((d:ℝ)+1) * Real.exp (-(s:ℝ)/n)^d / n
  else 0

theorem row (n s i : ℕ) (J : Finset ℕ) (hs : 0 < s) (hs' : s ≤ n) :
    ∑ j ∈ J, coeff n s i j ≤ 4 * ((n:ℝ) / (s:ℝ)^2) := by
  let D := fun j => n+1-(i+j)
  let t := J.filter (fun j => i+j ≤ n+1)
  let f (d : ℕ) := ((d:ℝ)+1) * Real.exp (-(s:ℝ)/n)^d
  have inj : ∀ a ∈ t, ∀ b ∈ t, D a = D b → a = b := by
    intro a ha b hb
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    unfold D
    omega
  have sub : t.image D ⊆ range (n+2) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [mem_range]
    unfold D
    omega
  calc
    _ = (∑ d ∈ t.image D, f d) / n := by
      rw [sum_image inj, sum_div]
      unfold t
      rw [sum_filter]
      rfl
    _ ≤ (∑ d ∈ range (n+2), f d) / n :=
      div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => by unfold f; positivity))
        (by positivity)
    _ ≤ _ := row_majorant n s _ hs hs'

theorem column (n s j : ℕ) (I : Finset ℕ) (hs : 0 < s) (hs' : s ≤ n) :
    ∑ i ∈ I, coeff n s i j ≤ 4 * ((n:ℝ) / (s:ℝ)^2) := by
  have symm (i : ℕ) : coeff n s i j = coeff n s j i := by
    unfold coeff
    rw [Nat.add_comm i j]
  simp_rw [symm]
  exact row n s j I hs hs'

/-- For one mode the projected pairings have absolute values at most
(X i + Y j)/2, where X and Y are squared projection norms. -/
theorem crossing (n s : ℕ) (I J : Finset ℕ) (hs : 0 < s) (hs' : s ≤ n)
    (X Y : ℕ → ℝ) (hx : ∀ i, 0 ≤ X i) (hy : ∀ j, 0 ≤ Y j)
    (P : ℕ → ℕ → ℂ) (hP : ∀ i ∈ I, ∀ j ∈ J, 2 * ‖P i j‖ ≤ X i + Y j) :
    ∑ i ∈ I, ∑ j ∈ J, coeff n s i j * (2 * ‖P i j‖) ≤
      4 * ((n:ℝ)/(s:ℝ)^2) * ((∑ i ∈ I, X i) + ∑ j ∈ J, Y j) := by
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, (coeff n s i j * X i + coeff n s i j * Y j) := by
      refine sum_le_sum (fun i hi => sum_le_sum (fun j hj => ?_))
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left (hP i hi j hj)
      unfold coeff
      split <;> positivity
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [mul_add]
      apply add_le_add
      · rw [mul_sum]
        apply sum_le_sum
        intro i _
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (row n s i J hs hs') (hx i)
      · rw [sum_comm, mul_sum]
        apply sum_le_sum
        intro j _
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (column n s j I hs hs') (hy j)

end Bidisc

/-! The logarithmic estimate in Section 3. The integral hypotheses are
separated from the geometric estimate and the disjoint-set summation. -/
namespace Bidisc
open MeasureTheory Set

theorem circle_identity (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) :
    ‖1 - (r:ℂ)^2 * z‖^2 = (1-r^2)^2 + r^2 * ‖1-z‖^2 := by
  have H : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
      ← Complex.ofReal_pow, Complex.normSq_ofReal, Complex.sq_norm, Complex.normSq_sub, H]
  simp [← Complex.ofReal_pow]
  ring

noncomputable def L (z : ℂ) := Real.log (2 / ‖1-z‖)

theorem log_step (z : ℂ) (hz : ‖z‖ = 1) (h : z ≠ 1) (r : ℝ) (hr : 0 < r) :
    L ((r:ℂ)^2 * z) ≤ L z - Real.log r := by
  have ha : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  have hb : r * ‖1-z‖ ≤ ‖1 - (r:ℂ)^2 * z‖ := by
    have H := circle_identity z hz r
    nlinarith only [H, sq_nonneg (1-r^2), norm_nonneg (1 - (r:ℂ)^2 * z),
      mul_pos hr ha, sq_nonneg (r*‖1-z‖ - ‖1 - (r:ℂ)^2 * z‖)]
  have hp := lt_of_lt_of_le (mul_pos hr ha) hb
  unfold L
  rw [Real.log_div (by norm_num) hp.ne', Real.log_div (by norm_num) ha.ne']
  have hi := Real.log_le_log (mul_pos hr ha) hb
  rw [Real.log_mul hr.ne' ha.ne'] at hi
  linarith

variable {X : Type*} [MeasurableSpace X]

/-- A k is the set remaining after k strips. On the part removed at the
next step the kth function is at least b. The next integral over the
surviving set can increase by at most d. -/
theorem first_entry (μ : Measure X) [IsFiniteMeasure μ] (A : ℕ → Set X)
    (F : ℕ → X → ℝ) (b d : ℝ) (n : ℕ) (start : A 0 = univ)
    (sets : ∀ k, MeasurableSet (A k)) (dec : ∀ k < n, A (k+1) ⊆ A k)
    (integr : ∀ k < n, Integrable (F k) μ)
    (high : ∀ k < n, ∀ x ∈ A k \ A (k+1), b ≤ F k x)
    (step : ∀ k < n, (∫ x in A (k+1), F (k+1) x ∂μ) ≤
      (∫ x in A (k+1), F k x ∂μ) + d)
    (last : 0 ≤ ∫ x in A n, F n x ∂μ) :
    b * μ.real (A n)ᶜ ≤ (∫ x, F 0 x ∂μ) + n*d := by
  have claim (k : ℕ) (hk : k ≤ n) :
      b * μ.real (A k)ᶜ + (∫ x in A k, F k x ∂μ) ≤ (∫ x, F 0 x ∂μ) + k*d := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      have lt : k < n := hk
      have split : (A k \ A (k+1)) ∪ A (k+1) = A k := by
        have := dec k lt
        exact Set.Subset.antisymm (union_subset (fun _ hx => hx.1) this)
          (fun x hx => by by_cases h : x ∈ A (k+1)
                          · exact Or.inr h
                          · exact Or.inl ⟨hx,h⟩)
      have hd : Disjoint (A k \ A (k+1)) (A (k+1)) := disjoint_sdiff_left
      have hi := setIntegral_union hd (sets (k+1)) (integr k lt).integrableOn
          (integr k lt).integrableOn
      have hm := measureReal_union (μ := μ) hd (sets (k+1))
      rw [split] at hi hm
      have h₁ := setIntegral_ge_of_const_le ((sets k).diff (sets (k+1)))
        (measure_ne_top μ _) (high k lt) (integr k lt).integrableOn
      have h₂ := ih lt.le
      rw [measureReal_compl (sets k)] at h₂
      rw [measureReal_compl (sets (k+1)), Nat.cast_succ]
      linarith only [h₁,h₂,hi,congrArg (fun t => b*t) hm,step k lt]
  exact le_trans (le_add_of_nonneg_right last) (claim n le_rfl)

/-- Logarithmic union bound after passing to product Haar measure. Z k
is the ratio on strip k (indices start at 0). Exact hits Z k = 1 can be
removed on a null set. The final function F n can be set to zero.
The integral comparison "poisson" is an input, not a proved Poisson formula. -/
theorem overlap (μ : Measure X) [IsProbabilityMeasure μ] (A : ℕ → Set X)
    (F : ℕ → X → ℝ) (Z : ℕ → X → ℂ) (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1)
    (n : ℕ) (hn : 0 < n) (start : A 0 = univ) (sets : ∀ k, MeasurableSet (A k))
    (strip : ∀ k < n, A (k+1) = {x ∈ A k | δ ≤ ‖1-Z k x‖})
    (circle : ∀ k < n, ∀ x, ‖Z k x‖ = 1 ∧ Z k x ≠ 1)
    (values : ∀ k < n, ∀ x, F k x = L (Z k x))
    (integr : ∀ k < n, Integrable (F k) μ)
    (initial : (∫ x, F 0 x ∂μ) = Real.log 2)
    (last : 0 ≤ ∫ x in A n, F n x ∂μ)
    (poisson : ∀ k < n, (∫ x in A (k+1), F (k+1) x ∂μ) ≤
      ∫ x in A (k+1), L ((Real.exp (-1 / (n:ℝ)):ℂ)^2 * Z k x) ∂μ)
    (radial : ∀ k < n, Integrable
      (fun x => L ((Real.exp (-1 / (n:ℝ)):ℂ)^2 * Z k x)) μ) :
    μ.real (A n)ᶜ ≤ (Real.log 2 + 1) / Real.log (2/δ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : 0 < Real.log (2/δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  rw [le_div_iff₀ hb, mul_comm, ← initial, ← mul_div_cancel₀ (1:ℝ) hn'.ne']
  refine first_entry μ A F _ _ n start sets ?_ integr ?_ ?_ last
  · intro k hk
    rw [strip k hk]
    exact fun _ hx => hx.1
  · intro k hk x hx
    have H : ‖1-Z k x‖ < δ := by
      by_contra! h
      exact hx.2 (by rw [strip k hk]; exact ⟨hx.1,h⟩)
    rw [values k hk]
    exact Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by norm_num)
        (norm_pos_iff.mpr (sub_ne_zero.mpr (circle k hk x).2.symm)) H.le)
  · intro k hk
    apply (poisson k hk).trans
    have hcomp : ∀ x ∈ A (k+1), L ((Real.exp (-1 / (n:ℝ)):ℂ)^2 * Z k x) ≤
        F k x + 1/(n:ℝ) := by
      intro x _
      rw [values k hk]
      have h := log_step (Z k x) (circle k hk x).1 (circle k hk x).2
        (Real.exp (-1 / (n:ℝ))) (Real.exp_pos _)
      rw [Real.log_exp, neg_div, sub_neg_eq_add] at h
      simpa only [neg_div] using h
    apply (setIntegral_mono_on (radial k hk).integrableOn
      ((integr k hk).add (integrable_const (1/(n:ℝ)))).integrableOn
      (sets (k+1)) hcomp).trans
    simp only [Pi.add_apply]
    rw [integral_add (integr k hk).integrableOn (integrable_const _),
      setIntegral_const, smul_eq_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) measureReal_le_one)

end Bidisc

/-! The measure-theoretic implication in Corollary 2, including infinite series.
The space H is represented by complex-valued functions through the map ev.
For the bidisc take H = H² and ev f x = f(x). -/
namespace Bidisc
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]

def WeakProduct (ev : H → X → ℂ) (F : X → ℂ) : Prop :=
  ∃ g h : ℕ → H, Summable (fun k => ‖g k‖ * ‖h k‖) ∧
    ∀ x, Tendsto (fun n => ∑ k ∈ range n, ev (g k) x * ev (h k) x) atTop (𝓝 (F x))

theorem weak_integrable (ν : Measure X) (ev : H → X → ℂ) (C : ℝ)
    (meas : ∀ f, AEStronglyMeasurable (ev f) ν)
    (embed : ∀ f, eLpNorm (ev f) 2 ν ≤ ENNReal.ofReal (C * ‖f‖))
    {F : X → ℂ} (hw : WeakProduct ev F) : Integrable F ν := by
  obtain ⟨g,h,hs,hlim⟩ := hw
  let u (k : ℕ) := ev (g k) * ev (h k)
  let S (n : ℕ) := ∑ k ∈ range n, u k
  have hm (k : ℕ) : AEStronglyMeasurable (u k) ν := (meas _).mul (meas _)
  have hS (n : ℕ) : AEStronglyMeasurable (S n) ν := by
    change AEStronglyMeasurable (fun x => S n x) ν
    simpa only [S, sum_apply] using
      (show AEStronglyMeasurable (fun x => ∑ k ∈ range n, u k x) ν from
        (range n).aestronglyMeasurable_sum (fun k _ => hm k))
  have hl : ∀ᵐ x ∂ν, Tendsto (fun n => S n x) atTop (𝓝 (F x)) := by
    apply ae_of_all
    intro x
    simpa only [S, sum_apply, u, Pi.mul_apply] using hlim x
  rw [← memLp_one_iff_integrable]
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hS hl, ?_⟩
  let B (k : ℕ) := C^2 * (‖g k‖ * ‖h k‖)
  have hB : Summable B := hs.mul_left (C^2)
  have hnon (k : ℕ) : 0 ≤ B k := by unfold B; positivity
  have hterm (k : ℕ) : eLpNorm (u k) 1 ν ≤ ENNReal.ofReal (B k) := by
    calc
      _ ≤ eLpNorm (ev (g k)) 2 ν * eLpNorm (ev (h k)) 2 ν :=
        eLpNorm_smul_le_mul_eLpNorm (meas (h k)) (meas (g k))
      _ ≤ ENNReal.ofReal (C * ‖g k‖) * ENNReal.ofReal (C * ‖h k‖) :=
        mul_le_mul' (embed _) (embed _)
      _ ≤ _ := by
        by_cases hc : 0 ≤ C
        · rw [← ENNReal.ofReal_mul (mul_nonneg hc (norm_nonneg _))]
          apply le_of_eq
          congr 1
          unfold B
          ring
        · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
              (le_of_not_ge hc) (norm_nonneg (g k))), zero_mul]
          exact bot_le
  apply lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm hS F hl)
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := ∑' k, B k))
  rw [ENNReal.ofReal_tsum_of_nonneg hnon hB]
  refine liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  exact hn.trans ((eLpNorm_sum_le (s := range n) (fun i _ => hm i) le_rfl).trans
    ((sum_le_sum (fun i _ => hterm i)).trans (ENNReal.sum_le_tsum _)))

theorem no_weak_product (ν : Measure X) (ev : H → X → ℂ) (C : ℝ)
    (meas : ∀ f, AEStronglyMeasurable (ev f) ν)
    (embed : ∀ f, eLpNorm (ev f) 2 ν ≤ ENNReal.ofReal (C * ‖f‖))
    {F : X → ℂ} (hF : ¬ Integrable F ν) : ¬ WeakProduct ev F :=
  fun hw => hF (weak_integrable ν ev C meas embed hw)

end Bidisc

/-! A direct route from finite tests to failure of weak factorization.
Only the exponent 1 is needed. Fatou and Baire replace the simultaneous
construction for all exponents in Section 5. -/
namespace Bidisc
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X A H : Type*} [MeasurableSpace X] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup H]

/-- Point evaluations on A are continuous. Small functions with arbitrarily
large L¹ norm force the existence of a single nonintegrable function. -/
theorem escape (ν : Measure X) (v : X → A →L[ℝ] ℂ)
    (meas : ∀ f, Measurable (fun x => v x f))
    (large : ∀ δ : ℝ, 0 < δ → ∀ B : ℝ≥0∞, B < ⊤ →
      ∃ f : A, ‖f‖ < δ ∧ B < eLpNorm (fun x => v x f) 1 ν) :
    ∃ f : A, ¬ Integrable (fun x => v x f) ν := by
  let V (f : A) (x : X) := v x f
  have hm (f : A) : AEStronglyMeasurable (V f) ν := (meas f).aestronglyMeasurable
  let K (j : ℕ) := {f : A | eLpNorm (V f) 1 ν ≤ (j:ℝ≥0∞)}
  have closed (j : ℕ) : IsClosed (K j) := by
    refine isSeqClosed_iff_isClosed.mp ?_
    intro u f hu hf
    have H := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1) (fun n => hm (u n)) (V f)
      (ae_of_all ν (fun x => ((v x).continuous.tendsto f).comp hf))
    refine H.trans (liminf_le_of_le (h := ?_))
    intro b hb
    obtain ⟨i,hi⟩ := hb.exists
    exact hi.trans (hu i)
  by_contra! h
  have cover : ⋃ j, K j = univ := by
    refine eq_univ_of_forall (fun f => ?_)
    obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt (memLp_one_iff_integrable.mpr (h f)).2.ne
    exact mem_iUnion.mpr ⟨j,hj.le⟩
  obtain ⟨j,f,hf⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf)
  obtain ⟨g,hg,hbig⟩ := large δ hδ (j+j) (by simp)
  have hg' : f+g ∈ K j := ball (by simpa [Metric.mem_ball, dist_eq_norm] using hg)
  have hdiff : V (f+g) - V f = V g := by ext x; simp [V]
  have H := eLpNorm_sub_le (hm (f+g)) (hm f) (p := 1) le_rfl
  rw [hdiff] at H
  exact not_lt_of_ge (H.trans (add_le_add hg' (interior_subset hf : f ∈ K j))) hbig

noncomputable def w (k : ℕ) : ℝ := 1 / 2 / 2^k
theorem wpos (k : ℕ) : 0 < w k := by unfold w; positivity
theorem wsum : ∑' k, ENNReal.ofReal (w k) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (wpos k).le) (summable_geometric_two' 1)]
  unfold w
  rw [tsum_geometric_two', ENNReal.ofReal_one]

noncomputable def mix (μ : ℕ → Measure X) : Measure X :=
  Measure.sum (fun k => ENNReal.ofReal (w k) • μ k)

theorem mix_probability (μ : ℕ → Measure X) (hμ : ∀ k, IsProbabilityMeasure (μ k)) :
    IsProbabilityMeasure (mix μ) := by
  constructor
  rw [mix, Measure.sum_apply _ MeasurableSet.univ]
  simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using wsum

theorem mix_bound (μ : ℕ → Measure X) (f : X → ℂ) (B : ℝ≥0∞)
    (hb : ∀ k, eLpNorm f 2 (μ k) ≤ B) :
    eLpNorm f 2 (mix μ) ≤ B := by
  have sq (ν : Measure X) : eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp), ENNReal.toReal_ofNat,
        one_div, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0)]
  suffices hh : eLpNorm f 2 (mix μ) ^ 2 ≤ B ^ 2 by
    exact le_of_not_gt (fun h => not_lt_of_ge hh (ENNReal.pow_lt_pow_left h (by norm_num)))
  rw [sq, mix, lintegral_sum_measure]
  calc
    _ ≤ ∑' k, ENNReal.ofReal (w k) * B^2 := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [lintegral_smul_measure, smul_eq_mul, ← sq]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (hb k) 2)
    _ = _ := by rw [ENNReal.tsum_mul_right, wsum, one_mul]

/-- A level set with height and mass at least c gives L¹ norm at least c². -/
theorem level_bound (μ : Measure X) (F : X → ℂ) (c : ℝ) (hc : 0 < c)
    (s : Set X) (hs : MeasurableSet s) (mass : ENNReal.ofReal c ≤ μ s)
    (height : ∀ x ∈ s, c ≤ ‖F x‖) : ENNReal.ofReal (c^2) ≤ eLpNorm F 1 μ := by
  rw [eLpNorm_one_eq_lintegral_enorm, sq, ENNReal.ofReal_mul hc.le]
  apply le_trans (mul_le_mul' le_rfl mass)
  rw [← lintegral_indicator_const hs]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact (ENNReal.ofReal_le_ofReal (height x hx)).trans_eq (ofReal_norm_eq_enorm _)
  · rw [indicator_of_not_mem hx]
    exact bot_le

/-- Finite-test reduction for the weak factorization problem.
A represents H¹, H represents H². All analytic input is explicit. -/
theorem separation (P : Measure X → Prop) (v : X → A →L[ℝ] ℂ) (ev : H → X → ℂ)
    (mA : ∀ f, Measurable (fun x => v x f)) (mH : ∀ f, Measurable (ev f))
    (C c : ℝ) (hc : 0 < c)
    (tests : ∀ ε : ℝ, 0 < ε → ∃ (μ : Measure X) (f : A) (s : Set X),
      IsProbabilityMeasure μ ∧
      (∀ g, eLpNorm (ev g) 2 μ ≤ ENNReal.ofReal (C * ‖g‖)) ∧
      ‖f‖ < ε ∧ MeasurableSet s ∧ ENNReal.ofReal c ≤ μ s ∧
      (∀ x ∈ s, c ≤ ‖v x f‖) ∧ P μ) :
    ∃ (ν : Measure X) (f : A), IsProbabilityMeasure ν ∧
      (∀ g, eLpNorm (ev g) 2 ν ≤ ENNReal.ofReal (C * ‖g‖)) ∧
      ¬ Integrable (fun x => v x f) ν ∧ ¬ WeakProduct ev (fun x => v x f) ∧
      ∃ μ : ℕ → Measure X, ν = mix μ ∧ ∀ k, P (μ k) ∧
        ∀ g, eLpNorm (ev g) 2 (μ k) ≤ ENNReal.ofReal (C * ‖g‖) := by
  let t (k : ℕ) := ((k:ℝ)+1) / (w k * c^2)
  have ht (k : ℕ) : 0 < t k := by
    have := wpos k
    unfold t
    positivity
  have Htest (k : ℕ) := tests ((1/((k:ℝ)+1)) / t k)
    (div_pos (by positivity) (ht k))
  choose μ f s h using Htest
  have emb (g : H) : eLpNorm (ev g) 2 (mix μ) ≤ ENNReal.ofReal (C * ‖g‖) :=
    mix_bound μ (ev g) _ (fun k => (h k).2.1 g)
  suffices Hbad : ∃ f : A, ¬ Integrable (fun x => v x f) (mix μ) by
    obtain ⟨F,hF⟩ := Hbad
    exact ⟨mix μ, F, mix_probability μ (fun k => (h k).1), emb, hF,
      no_weak_product (mix μ) ev C (fun g => (mH g).aestronglyMeasurable) emb hF,
      μ,rfl,fun k => ⟨(h k).2.2.2.2.2.2,(h k).2.1⟩⟩
  apply escape (mix μ) v mA
  intro δ hδ B hB
  have small := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  have big := ENNReal.tendsto_nat_nhds_top.eventually (lt_mem_nhds hB)
  obtain ⟨k,hk,hk'⟩ := (small.and big).exists
  obtain ⟨_,_,hf,hs,mass,height,_⟩ := h k
  refine ⟨t k • f k, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht k), mul_comm]
    exact lt_trans ((lt_div_iff₀ (ht k)).mp hf) hk
  · let F := fun x => v x (f k)
    have hlev := level_bound (μ k) F c hc (s k) hs mass height
    have hdom : ENNReal.ofReal (w k) * ENNReal.ofReal (c^2) ≤ eLpNorm F 1 (mix μ) := by
      apply le_trans (mul_le_mul' le_rfl hlev)
      rw [← eLpNorm_one_smul_measure]
      exact eLpNorm_mono_measure _ (Measure.le_sum (fun j => ENNReal.ofReal (w j) • μ j) k)
    have heq : (fun x => v x (t k • f k)) = t k • F := by
      funext x
      exact map_smul (v x) _ _
    rw [heq, eLpNorm_const_smul, Real.enorm_of_nonneg (ht k).le]
    apply lt_of_lt_of_le _ (mul_le_mul' le_rfl hdom)
    rw [← ENNReal.ofReal_mul (wpos k).le, ← ENNReal.ofReal_mul (ht k).le,
        show t k * (w k * c^2) = (k:ℝ) + 1 from
          div_mul_cancel₀ _ (mul_pos (wpos k) (pow_pos hc 2)).ne']
    apply lt_of_lt_of_le hk'
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end Bidisc

/-! Finite propagation for the successive Blaschke factors. Work in a
complex Hilbert space with an isometry S and a unit wandering vector u.
Multiplication by z on H² is the motivating example. -/
namespace Bidisc
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
abbrev Iso (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  E →ₗᵢ[ℂ] E
variable (S : Iso E) (u : E)

theorem power_eval (T : Iso E) (n : ℕ) (x : E) : (T^n) x = T^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl

def mon (m : ℕ) (j : Fin m) : E := (S^j.val) u
def pol (m : ℕ) : Submodule ℂ E := Submodule.span ℂ (Set.range (mon S u m))

theorem below (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) {j m : ℕ} (hj : j < m) (x : E) :
    ⟪(S^j) u,(S^m) x⟫_ℂ = 0 := by
  obtain ⟨k,hk⟩ : ∃ k, m = j + (1+k) := ⟨m-j-1, by omega⟩
  rw [hk, pow_add, pow_add, pow_one]
  change ⟪(S^j) u,(S^j) (S ((S^k) x))⟫_ℂ = 0
  rw [LinearIsometry.inner_map_map, hu]

theorem mon_ortho (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) (m : ℕ) :
    Orthonormal ℂ (mon S u m) := by
  constructor
  · intro j
    rw [mon, LinearIsometry.norm_map, unit]
  · intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact below S u hu h u
    · exact inner_eq_zero_symm.mp (below S u hu h u)

theorem pol_mono {m l : ℕ} (hm : m ≤ l) : pol S u m ≤ pol S u l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩,rfl⟩)

theorem shift_pol {m : ℕ} (d : ℕ) {x : E} (hx : x ∈ pol S u m) :
    (S^d) x ∈ pol S u (m+d) := by
  unfold pol at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    apply Submodule.subset_span
    refine ⟨⟨d+i.val, by omega⟩,?_⟩
    simp only [mon, pow_add]
    rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul a y _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- An isometry can be approximated with b extra coefficients, to relative
error ε. The approximant can always be taken of norm at most the input norm. -/
def Band (T : Iso E) (b : ℕ) (ε : ℝ) : Prop :=
  ∀ (m : ℕ) (x : E), x ∈ pol S u m →
    ∃ y ∈ pol S u (m+b), ‖y‖ ≤ ‖x‖ ∧ ‖T x-y‖ ≤ ε*‖x‖

theorem band_mul {T R : Iso E} {a b : ℕ} {ε δ : ℝ}
    (ht : Band S u T a ε) (hr : Band S u R b δ) (hp : 0 ≤ ε) :
    Band S u (T*R) (b+a) (δ+ε) := by
  intro m x hx
  obtain ⟨y,hy,hy',ey⟩ := hr m x hx
  obtain ⟨z,hz,hz',ez⟩ := ht (m+b) y hy
  rw [← Nat.add_assoc]
  refine ⟨z,hz,hz'.trans hy',?_⟩
  change ‖T (R x)-z‖ ≤ _
  calc
    _ ≤ ‖T (R x)-T y‖ + ‖T y-z‖ := by simpa only [dist_eq_norm] using dist_triangle (T (R x)) (T y) z
    _ ≤ _ := by
      rw [← map_sub, LinearIsometry.norm_map, add_mul]
      exact add_le_add ey (ez.trans (mul_le_mul_of_nonneg_left hy' hp))

theorem band_pow {T : Iso E} {a : ℕ} {ε : ℝ} (ht : Band S u T a ε)
    (hp : 0 ≤ ε) (s : ℕ) : Band S u (T^s) (s*a) (s*ε) := by
  induction s with
  | zero =>
    simp only [pow_zero, zero_mul, Nat.cast_zero]
    intro m x hx
    refine ⟨x,hx,le_rfl,?_⟩
    change ‖x-x‖ ≤ _
    simp
  | succ s ih =>
    rw [pow_succ', Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact band_mul S u ht ih hp

/-- The recursion for T = β(S^d) is itself a polynomial approximation
algorithm. Starting at zero, each step multiplies the error by r. -/
theorem truncate_factor {T : Iso E} {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    (eq : ∀ x, T x - (r:ℂ) • x = (S^d) (x - (r:ℂ) • T x))
    (L m : ℕ) (x : E) (hx : x ∈ pol S u m) :
    ∃ y ∈ pol S u (m+L*d), ‖T x-y‖ ≤ r^L*‖x‖ := by
  induction L with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ L ih =>
    obtain ⟨y,hy,he⟩ := ih
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have hx' := pol_mono S u (Nat.le_add_right m (L*d)) hx
    refine ⟨(r:ℂ) • x + (S^d) (x - (r:ℂ) • y),
      Submodule.add_mem _ (Submodule.smul_mem _ _ (pol_mono S u (by omega) hx))
        (shift_pol S u d (Submodule.sub_mem _ hx' (Submodule.smul_mem _ _ hy))),?_⟩
    rw [← sub_sub, eq, ← map_sub, sub_sub_sub_cancel_left, ← smul_sub,
        LinearIsometry.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
        norm_sub_rev y, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left he hr

theorem band_factor (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    {T : Iso E} {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    (eq : ∀ x, T x - (r:ℂ) • x = (S^d) (x - (r:ℂ) • T x))
    (L b : ℕ) (hb : d ≤ b) : Band S u T (L*b) (r^L) := by
  intro m x hx
  obtain ⟨y,hy,he⟩ := truncate_factor S u hr eq L m x hx
  let v := mon S u (m+L*d)
  have ho : Orthonormal ℂ v := mon_ortho S u unit hu _
  let z := proj v (T x)
  have hz : z ∈ pol S u (m+L*d) := proj_mem v (T x)
  have best (t : E) (ht : t ∈ pol S u (m+L*d)) :
      ‖T x-t‖^2 = ‖z-t‖^2 + ‖T x-z‖^2 := by
    have H := proj_pair ho (T x) (Submodule.sub_mem _ hz ht)
    have hperp : ⟪z-t,T x-z⟫_ℂ = 0 := by rw [inner_sub_right]; exact sub_eq_zero.mpr H
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp
    rw [show z-t+(T x-z) = T x-t by abel] at h
    simpa only [sq] using h
  refine ⟨z,pol_mono S u (Nat.add_le_add_left (Nat.mul_le_mul_left L hb) m) hz,?_,?_⟩
  · have H := best 0 (Submodule.zero_mem _)
    rw [sub_zero, sub_zero, LinearIsometry.norm_map] at H
    nlinarith [norm_nonneg x, sq_nonneg ‖T x-z‖]
  · apply le_trans _ he
    nlinarith [best y hy, sq_nonneg ‖z-y‖, norm_nonneg (T x-y)]

end Bidisc

/-! A lacunary product of Blaschke factors constructed from the shift.
Indexing starts with B₁=S. The factor at step k+1 uses the power N^(k+1). -/
namespace Bidisc
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem transform_commutes {S T R : Iso E} {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (eq : ∀ x, T x - (r:ℂ) • x = S (x - (r:ℂ) • T x)) (h : Commute S R) :
    Commute T R := by
  apply LinearIsometry.ext
  intro x
  change T (R x) = R (T x)
  have he : R (T x) - (r:ℂ) • R x = S (R x - (r:ℂ) • R (T x)) := by
    rw [← map_smul R, ← map_smul R, ← map_sub, eq, ← map_sub]
    exact DFunLike.congr_fun h.eq.symm _
  have sub := congrArg₂ (· - ·) (eq (R x)) he
  dsimp only at sub
  rw [sub_sub_sub_cancel_right, ← map_sub, sub_sub_sub_cancel_left, ← smul_sub] at sub
  have H := congrArg norm sub
  rw [LinearIsometry.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, norm_sub_rev (R (T x))] at H
  by_contra hn
  exact (ne_of_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) hr')) H.symm

variable [CompleteSpace E]

noncomputable def radius (n : ℕ) := Real.exp (-1/(n:ℝ))
theorem radius_pos (n : ℕ) : 0 < radius n := Real.exp_pos _
theorem radius_lt {n : ℕ} (hn : 0 < n) : radius n < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))

variable (S : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

noncomputable def factor (d : ℕ) : Iso E :=
  Classical.choose (transform (S^d) (radius n) (radius_pos n).le (radius_lt hn))

theorem factor_formula (d : ℕ) (x : E) :
    factor S hn d x - (radius n:ℂ) • x =
      (S^d) (x - (radius n:ℂ) • factor S hn d x) :=
  Classical.choose_spec (transform (S^d) (radius n) (radius_pos n).le (radius_lt hn)) x

noncomputable def product : ℕ → Iso E
  | 0 => S
  | k+1 => factor S hn (N^(k+1)) * product k

theorem product_commutes (k : ℕ) : Commute S (product S hn N k) := by
  induction k with
  | zero => exact Commute.refl _
  | succ k ih =>
    rw [product]
    exact Commute.mul_right (transform_commutes (radius_pos n).le (radius_lt hn)
      (factor_formula S hn _) ((Commute.refl S).pow_left _)).symm ih

theorem split_power (k s : ℕ) : (product S hn N (k+1))^s =
    (factor S hn (N^(k+1)))^s * (product S hn N k)^s := by
  rw [product]
  exact (transform_commutes (radius_pos n).le (radius_lt hn)
    (factor_formula S hn _) ((product_commutes S hn N k).pow_left _)).mul_pow _

variable (u : E)
theorem product_band (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    (hN : 0 < N) (L k b : ℕ) (hb : N^k ≤ b) :
    Band S u (product S hn N k) (1+k*(L*b)) (k*(radius n)^L) := by
  induction k with
  | zero =>
    simp only [product, zero_mul, Nat.cast_zero, add_zero]
    intro m x hx
    refine ⟨S x,?_,(S.norm_map x).le,by simp⟩
    simpa using shift_pol S u 1 hx
  | succ k ih =>
    have h₁ := band_factor S u unit hu (radius_pos n).le
      (factor_formula S hn (N^(k+1))) L b hb
    have h₂ := ih ((Nat.pow_le_pow_right hN (Nat.le_succ k)).trans hb)
    rw [product, Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
    exact band_mul S u h₁ h₂ (pow_nonneg (radius_pos _).le _)

end Bidisc

/-! The quantitative cutoff for (11) is uniform over the rows and all the
Fourier modes. In the indexing of the manuscript i = k+2. -/
namespace Bidisc
open Filter Finset
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Iso E) (u : E)

theorem orbit_span (T : Iso E) (s m : ℕ) :
    Submodule.span ℂ (Set.range (orbit T (mon S u m) s)) =
      Submodule.map (T^s).toLinearMap (pol S u m) := by
  have H : orbit T (mon S u m) s = (T^s) ∘ (mon S u m) := by
    funext j
    rw [Function.comp_apply, power_eval]
    rfl
  rw [H, Set.range_comp]
  unfold pol
  rw [Submodule.map_span]
  rfl

theorem width {n L N : ℕ} (hN : 1 + n*(1+n*L) ≤ N)
    (k s : ℕ) (hk : k ≤ n) (hs : s ≤ n) :
    N^k + s*(1+k*(L*N^k)) ≤ N^(k+1) := by
  have h : 0 < N := by omega
  calc
    _ ≤ N^k + n*(N^k + n*(L*N^k)) :=
      Nat.add_le_add_left (Nat.mul_le_mul hs
        (Nat.add_le_add (Nat.one_le_pow _ _ h) (Nat.mul_le_mul_right _ hk))) _
    _ = (1+n*(1+n*L))*N^k := by ring
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hN

theorem choose_length (n : ℕ) (hn : 0 < n) :
    ∃ L : ℕ, (n:ℝ)*(n*(radius n)^L) ≤ 1/n := by
  have H := ((tendsto_pow_atTop_nhds_zero_of_lt_one (radius_pos n).le
    (radius_lt hn)).const_mul (n:ℝ)).const_mul (n:ℝ)
  rw [mul_zero,mul_zero] at H
  obtain ⟨L,hL⟩ := (H.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (n:ℝ) by positivity))).exists
  exact ⟨L,hL.le⟩

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n)

theorem factor_low {m : ℕ} (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    (j : Fin m) (x : E) :
    ⟪mon S u m j, factor S hn m x⟫_ℂ = (radius n:ℂ) * ⟪mon S u m j,x⟫_ℂ := by
  have H := below S u hu j.isLt (x - (radius n:ℂ) • factor S hn m x)
  rw [← factor_formula, inner_sub_right, inner_smul_right] at H
  exact sub_eq_zero.mp H

theorem approximation (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    {L N : ℕ} (hL : (n:ℝ)*(n*(radius n)^L) ≤ 1/n)
    (hN : 1 + n*(1+n*L) ≤ N) (k s : ℕ) (hk : k ≤ n) (hs : s ≤ n)
    (y : E) (hy : y ∈ Submodule.span ℂ (Set.range
      (orbit (product S hn N (k+1)) (mon S u (N^k)) s))) :
    ∃ z ∈ Submodule.span ℂ (Set.range
      (orbit (factor S hn (N^(k+1))) (mon S u (N^(k+1))) s)),
      ‖y-z‖ ≤ (1/(n:ℝ))*‖y‖ := by
  rw [orbit_span, Submodule.mem_map] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  have hp := (radius_pos n).le
  have H := product_band S hn N u unit hu (by omega) L k (N^k) le_rfl
  obtain ⟨p,hp',_,he⟩ := band_pow S u H (by positivity) s _ x hx
  let T := factor S hn (N^(k+1))
  refine ⟨(T^s) p,?_,?_⟩
  · rw [orbit_span]
    exact Submodule.mem_map.mpr ⟨p,pol_mono S u (width hN k s hk hs) hp',rfl⟩
  · have hb : (s:ℝ)*(k*(radius n)^L) ≤ 1/n := by
      exact le_trans (mul_le_mul (Nat.cast_le.mpr hs)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
        (by positivity) (by positivity)) hL
    change ‖((product S hn N (k+1))^s) x - (T^s) p‖ ≤
      (1/(n:ℝ))*‖((product S hn N (k+1))^s) x‖
    rw [LinearIsometry.norm_map, split_power]
    change ‖(T^s) (((product S hn N k)^s) x) - (T^s) p‖ ≤ _
    rw [← map_sub, LinearIsometry.norm_map]
    exact he.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- The shift version of (11) for the actual recursively defined product.
There is no approximation or multiplier hypothesis in this theorem. -/
theorem lacunary_square (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ n, ∀ h : E,
      (∀ a, ⟪mon S u (N^(k+1)) a,h⟫_ℂ = 0) →
      ∑ t ∈ range (n-1), (n:ℝ) / ((t:ℝ)+1)^2 *
        energy (product S hn N (k+1)) (mon S u (N^k)) h (t+1) ≤ 66 * ‖h‖^2 := by
  obtain ⟨L,hL⟩ := choose_length n hn
  filter_upwards [eventually_ge_atTop (1+n*(1+n*L))] with N hN
  intro k hk h hh
  exact eq11 (factor S hn (N^(k+1))) (mon S u (N^(k+1)))
    (orbit (product S hn N (k+1)) (mon S u (N^k))) h n hn
    (mon_ortho S u unit hu _) (factor_low S u hn hu) hh
    (orbit_ortho _ _ (mon_ortho S u unit hu _))
    (fun s _ hs => approximation S u hn unit hu hL hN k s hk hs.le)

end Bidisc

/-! Slicing a bidisc polynomial by one Fourier index. The block with
index i has frequencies [N^(i-1), N^i). Only i ≥ 3 is needed here. -/
namespace Bidisc
open Finset Filter
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Iso E) (u : E)
def block (N i : ℕ) := Ico (N^(i-1)) (N^i)
def rows (n : ℕ) := Ico 3 (n+1)
def slice (N i : ℕ) (f : ℕ → ℕ → ℂ) (b : ℕ) :=
  ∑ a ∈ block N i, f a b • (S^a) u
noncomputable def mass (m : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ a ∈ range m, ∑ b ∈ range m, ‖f a b‖^2

theorem powers_ortho (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) :
    Orthonormal ℂ (fun a : ℕ => (S^a) u) := by
  constructor
  · intro j
    rw [LinearIsometry.norm_map, unit]
  · intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact below S u hu h u
    · exact inner_eq_zero_symm.mp (below S u hu h u)

theorem slice_norm (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    (N i : ℕ) (f : ℕ → ℕ → ℂ) (b : ℕ) :
    ‖slice S u N i f b‖^2 = ∑ a ∈ block N i, ‖f a b‖^2 := by
  apply Complex.ofReal_injective
  erw [Complex.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (slice S u N i f b),
       slice, (powers_ortho S u unit hu).inner_sum (fun a => f a b) (fun a => f a b),
       Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem slice_high (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    (N i : ℕ) (f : ℕ → ℕ → ℂ) (b : ℕ) (a : Fin (N^(i-1))) :
    ⟪mon S u _ a,slice S u N i f b⟫_ℂ = 0 := by
  rw [slice, inner_sum]
  apply sum_eq_zero
  intro j hj
  rw [inner_smul_right, mon, below S u hu (lt_of_lt_of_le a.isLt (mem_Ico.mp hj).1), mul_zero]

theorem slices_total (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    (N n : ℕ) (hN : 0 < N) (f : ℕ → ℕ → ℂ) :
    ∑ i ∈ rows n, ∑ b ∈ range (N^n), ‖slice S u N i f b‖^2 ≤ mass (N^n) f := by
  let G (j : ℕ) := ∑ a ∈ range (N^j), ∑ b ∈ range (N^n), ‖f a b‖^2
  have H (i : ℕ) : (∑ b ∈ range (N^n), ‖slice S u N (i+1) f b‖^2) = G (i+1) - G i := by
    simp_rw [slice_norm S u unit hu]
    rw [sum_comm]
    unfold block
    rw [sum_Ico_eq_sub _ (Nat.pow_le_pow_right hN (Nat.sub_le _ _))]
    rfl
  calc
    _ ≤ ∑ i ∈ Ico 1 (n+1), ∑ b ∈ range (N^n), ‖slice S u N i f b‖^2 := by
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_Ico.mpr ⟨le_trans (by decide : 1 ≤ 3) (mem_Ico.mp hi).1,
          (mem_Ico.mp hi).2⟩) (by intros; positivity)
    _ = G n - G 0 := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simpa only [Nat.add_comm 1, H] using
        (show (∑ i ∈ range n, ∑ b ∈ range (N^n), ‖slice S u N (i+1) f b‖^2)
          = G n - G 0 by simp_rw [H]; exact sum_range_sub G n)
    _ ≤ _ := sub_le_self _ (by unfold G; positivity)

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n)

noncomputable def entry (N i s : ℕ) (f : ℕ → ℕ → ℂ) (a b : ℕ) :=
  ⟪(product S hn N (i-1))^[s] ((S^a) u), slice S u N i f b⟫_ℂ

noncomputable def sliceEnergy (N s : ℕ) (f : ℕ → ℕ → ℂ) (i : ℕ) :=
  ∑ b ∈ range (N^n), ∑ a ∈ range (N^(i-2)), ‖entry S u hn N i s f a b‖^2

theorem slice_square (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℕ → ℂ,
      ∑ t ∈ range (n-1), (n:ℝ) / ((t:ℝ)+1)^2 *
        (∑ i ∈ rows n, sliceEnergy S u hn N (t+1) f i) ≤ 66 * mass (N^n) f := by
  filter_upwards [lacunary_square S u hn unit hu, eventually_gt_atTop 0] with N H hN
  intro f
  apply le_trans _ (mul_le_mul_of_nonneg_left (slices_total S u unit hu N n hN f)
    (by norm_num : (0:ℝ) ≤ 66))
  simp only [sliceEnergy, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  have hh := H (i-2) (by omega) (slice S u N i f b)
  rw [show i-2+1 = i-1 by omega] at hh
  have hp := hh (slice_high S u hu N i f b)
  apply le_trans _ hp
  apply sum_le_sum
  intro t _
  rw [← mul_sum, ← Fin.sum_univ_eq_sum_range]
  exact le_rfl

end Bidisc

/-! Opposite-order pairings for arbitrary Fourier coefficient arrays.
The factor 2 accounts for interchanging the two blocks. -/
namespace Bidisc
open Finset Filter
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S W : Iso E) (u : E) {n : ℕ} (hn : 0 < n)

def transpose (f : ℕ → ℕ → ℂ) (i j : ℕ) := f j i

noncomputable def pairing (N s : ℕ) (f : ℕ → ℕ → ℂ) (i j : ℕ) :=
  ∑ b ∈ range (N^(j-2)), ∑ a ∈ range (N^(i-2)),
    entry S u hn N i s f a b * conj (entry W u hn N j s (transpose f) b a)

theorem pairing_bound (N s : ℕ) (hN : 0 < N) (f : ℕ → ℕ → ℂ)
    (i : ℕ) (hi : i ∈ rows n) (j : ℕ) (hj : j ∈ rows n) :
    2 * ‖pairing S W u hn N s f i j‖ ≤ sliceEnergy S u hn N s f i +
      sliceEnergy W u hn N s (transpose f) j := by
  let X := entry S u hn N i s f
  let Y := entry W u hn N j s (transpose f)
  have hi' := (mem_Ico.mp hi).2
  have hj' := (mem_Ico.mp hj).2
  unfold pairing
  calc
    _ ≤ 2 * ∑ b ∈ range (N^(j-2)), ‖∑ a ∈ range (N^(i-2)), X a b * conj (Y b a)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ ∑ b ∈ range (N^(j-2)), ∑ a ∈ range (N^(i-2)), (‖X a b‖^2 + ‖Y b a‖^2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro b _
      apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖X a b‖ - ‖Y b a‖)]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      apply add_le_add
      · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.pow_le_pow_right hN
          (by omega : j-2 ≤ n))) (by intros; positivity)
      · rw [sum_comm]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.pow_le_pow_right hN
          (by omega : i-2 ≤ n))) (by intros; positivity)

/-- The absolute sum with c_s replaced by its upper bound 1/n. -/
noncomputable def opposite (N : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ t ∈ range (n-1), ∑ i ∈ rows n, ∑ j ∈ rows n,
    coeff n (t+1) i j * (2 * ‖pairing S W u hn N (t+1) f i j‖)

theorem opposite_bound (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) (hv : ∀ x, ⟪u,W x⟫_ℂ = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℕ → ℂ,
      opposite S W u hn N f ≤ 528 * mass (N^n) f := by
  filter_upwards [slice_square S u hn unit hu, slice_square W u hn unit hv, eventually_gt_atTop 0] with N H H₂ hN
  intro f
  let B (T : Iso E) (g : ℕ → ℕ → ℂ) (t : ℕ) :=
    (n:ℝ) / ((t:ℝ)+1)^2 * (∑ i ∈ rows n, sliceEnergy T u hn N (t+1) g i)
  have h₁ : ∑ t ∈ range (n-1), B S f t ≤ 66 * mass (N^n) f := H f
  have h₂ : ∑ t ∈ range (n-1), B W (transpose f) t ≤ 66 * mass (N^n) f := by
    have H' := H₂ (transpose f)
    rw [show mass (N^n) (transpose f) = mass (N^n) f from sum_comm] at H'
    exact H'
  calc
    _ ≤ ∑ t ∈ range (n-1), 4 * (B S f t + B W (transpose f) t) := by
      apply sum_le_sum
      intro t ht
      have h := mem_range.mp ht
      have hc := crossing n (t+1) (rows n) (rows n) (by omega) (by omega)
        (sliceEnergy S u hn N (t+1) f) (sliceEnergy W u hn N (t+1) (transpose f))
        (fun i => by unfold sliceEnergy; positivity) (fun j => by unfold sliceEnergy; positivity)
        (pairing S W u hn N (t+1) f) (pairing_bound S W u hn N (t+1) hN f)
      rw [Nat.cast_succ, mul_assoc, mul_add ((n:ℝ) / ((t:ℝ)+1)^2)] at hc
      exact hc
    _ ≤ _ := by rw [← mul_sum, sum_add_distrib]; linarith

end Bidisc
/-! Compression of high Blaschke factors and separation of the two shifts.
In the bidisc, Low S m means that the degree in the S coordinate is < m.
The other coordinate preserves this subspace. -/
namespace Bidisc
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S W : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

def Low (m : ℕ) (x : E) := ∀ y, ⟪x,(S^m) y⟫_ℂ = 0

def Separate := ∀ (m : ℕ) (x : E), Low S m x → Low S m (W x)

omit [CompleteSpace E] in
theorem low_mono {l m : ℕ} (h : l ≤ m) {x : E} (hx : Low S l x) : Low S m x := by
  intro y
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hx ((S^k) y)

theorem factor_compress {d m : ℕ} (hm : m ≤ d) {x : E} (hx : Low S m x) (y : E) :
    ⟪x,factor S hn d y⟫_ℂ = (radius n:ℂ)*⟪x,y⟫_ℂ := by
  have H := low_mono S hm hx (y - (radius n:ℂ) • factor S hn d y)
  rw [← factor_formula, inner_sub_right, inner_smul_right] at H
  exact sub_eq_zero.mp H

theorem prod_compress (hN : 0 < N) (i a : ℕ) (hi : i ≤ a)
    {x : E} (hx : Low S (N^(i+1)) x) (s : ℕ) (y : E) :
    ⟪x,(product S hn N a ^ s) y⟫_ℂ =
      (radius n:ℂ)^((a-i)*s)*⟪x,(product S hn N i ^ s) y⟫_ℂ := by
  induction a,hi using Nat.le_induction with
  | base => simp
  | succ a h ih =>
    have step (k : ℕ) (z : E) : ⟪x,((factor S hn (N^(a+1)))^k) z⟫_ℂ =
        (radius n:ℂ)^k * ⟪x,z⟫_ℂ := by
      induction k with
      | zero => rw [pow_zero, pow_zero, one_mul]; rfl
      | succ k ihk =>
        rw [pow_succ' _ k, pow_succ' (radius n:ℂ) k, mul_assoc]
        exact (factor_compress S hn (Nat.pow_le_pow_right hN (Nat.succ_le_succ h)) hx _).trans
          (congrArg ((radius n:ℂ) * ·) ihk)
    rw [split_power, show a+1-i=1+(a-i) by omega, add_mul, one_mul, pow_add (radius n:ℂ), mul_assoc]
    exact (step s ((product S hn N a ^ s) y)).trans (congrArg ((radius n:ℂ)^s * ·) ih)

theorem prod_commute_right (h : Commute S W) (a : ℕ) :
    Commute (product S hn N a) W := by
  induction a with
  | zero => exact h
  | succ a ih =>
    rw [product]
    exact Commute.mul_left (transform_commutes (radius_pos n).le (radius_lt hn)
      (factor_formula S hn _) (h.pow_left _)) ih

theorem prod_commute (h : Commute S W) (a b : ℕ) :
    Commute (product S hn N a) (product W hn N b) :=
  prod_commute_right S _ hn N (prod_commute_right W S hn N h.symm b).symm a

omit [CompleteSpace E] in
theorem low_power (sep : Separate S W) (m k : ℕ) {x : E} (hx : Low S m x) :
    Low S m ((W^k) x) := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [pow_succ']; exact sep m _ ih

theorem low_factor (sep : Separate S W) (d : ℕ) : Separate S (factor W hn d) := by
  intro m x hx
  let T := factor W hn d
  let r := radius n
  have hr : 0 < r := radius_pos _
  have aux (k : ℕ) : ∃ z, Low S m z ∧ ‖T x - z‖ ≤ r^k * ‖x‖ := by
    induction k with
    | zero => exact ⟨0,fun _ => inner_zero_left _,by simp⟩
    | succ k ih =>
      obtain ⟨z,hz,he⟩ := ih
      refine ⟨(r:ℂ) • x + (W^d) (x - (r:ℂ) • z),?_,?_⟩
      · have hv : Low S m (x - (r:ℂ) • z) := by
          intro y
          rw [inner_sub_left, inner_smul_left, hx, hz, mul_zero, sub_zero]
        intro y
        rw [inner_add_left, inner_smul_left, hx, low_power S W sep m d hv, mul_zero, add_zero]
      · have hT : T x - (r:ℂ) • x = (W^d) (x - (r:ℂ) • T x) := factor_formula W hn d x
        rw [← sub_sub, hT, ← map_sub, sub_sub_sub_cancel_left, ← smul_sub,
          LinearIsometry.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr.le, norm_sub_rev z, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left he hr.le
  intro y
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le (radius_lt hn)).mul_const
    ‖x‖).mul_const ‖(S^m) y‖
  rw [zero_mul,zero_mul] at lim
  apply ge_of_tendsto lim
  apply Filter.Eventually.of_forall
  intro k
  obtain ⟨z,hz,he⟩ := aux k
  have H := norm_inner_le_norm (𝕜 := ℂ) (T x-z) ((S^m) y)
  rw [inner_sub_left,hz,sub_zero] at H
  exact H.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem low_product (sep : Separate S W) (a : ℕ) : Separate S (product W hn N a) := by
  induction a with
  | zero => exact sep
  | succ a ih =>
    rw [product]
    exact fun m x hx => low_factor S W hn sep _ m _ (ih m x hx)

end Bidisc

/-! The operator K(A,B) is the normalized divided difference for two
commuting isometries. Its Gram matrix compresses to geometric factors. -/
namespace Bidisc
open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def atom (A B : Iso E) (n k : ℕ) : Iso E := A^k * B^(n-1-k)

noncomputable def kernel (A B : Iso E) (n : ℕ) : E →ₗ[ℂ] E :=
  ((n:ℂ)⁻¹) • (∑ k ∈ range n, (atom A B n k).toLinearMap)

theorem gram_entry {A B : Iso E} (h : Commute A B) {k l n : ℕ} (hk : k < n)
    (hl : l ≤ k) (x y : E) :
    ⟪atom A B n k x,atom A B n l y⟫_ℂ = ⟪(A^(k-l)) x,(B^(k-l)) y⟫_ℂ := by
  let T := A^l * B^(n-1-k)
  have he : atom A B n k = T * A^(k-l) := by
    unfold atom T
    rw [mul_assoc, (h.pow_pow (k-l) (n-1-k)).eq.symm, ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le hl]
  have hf : atom A B n l = T * B^(k-l) := by
    unfold atom T
    rw [mul_assoc, ← pow_add, show n-1-k+(k-l) = n-1-l by omega]
  rw [he,hf]
  exact T.inner_map_map _ _

theorem kernel_norm (A B : Iso E) (n : ℕ) (hn : 0 < n) (x : E) :
    (n:ℝ)^2 * ‖kernel A B n x‖^2 =
    ‖∑ k ∈ range n, ∑ l ∈ range n, ⟪atom A B n k x,atom A B n l x⟫_ℂ‖ := by
  let w := ∑ k ∈ range n, atom A B n k x
  have H : (∑ k ∈ range n, ∑ l ∈ range n, ⟪atom A B n k x,atom A B n l x⟫_ℂ)
      = ⟪w,w⟫_ℂ := by
    unfold w
    simp only [sum_inner, inner_sum]
    exact sum_comm
  rw [H, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), kernel, LinearMap.smul_apply, LinearMap.sum_apply,
    norm_smul, norm_inv, Complex.norm_natCast]
  change (n:ℝ)^2 * (((n:ℝ)⁻¹)*‖w‖)^2 = ‖w‖^2
  field_simp

variable [CompleteSpace E] (S W : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

noncomputable def rectangle (i j : ℕ) :=
  kernel (product S hn N i) (product W hn N j) n

noncomputable def term (i j k : ℕ) :=
  atom (product S hn N i) (product W hn N j) n k

theorem compress_entry (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j a b : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    {x y : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) y)
    {k l : ℕ} (hk : k < n) (hl : l ≤ k) :
    ⟪term S W hn N a b k x,term S W hn N a b l y⟫_ℂ =
    ((radius n:ℂ)^((a-i+(b-j))*(k-l))) *
    ⟪term S W hn N i j k x,term S W hn N i j l y⟫_ℂ := by
  unfold term
  rw [gram_entry (prod_commute S W hn N hc a b) hk hl,
      gram_entry (prod_commute S W hn N hc i j) hk hl]
  have h₁ := low_power W _ (low_product W S hn N hw a) _ (k-l) hx
  have h₂ := low_power S _ (low_product S W hn N hz j) _ (k-l) hy
  rw [prod_compress W hn N hN j b hj h₁, ← inner_conj_symm
    ((product S hn N a ^ (k-l)) x) ((product W hn N j ^ (k-l)) y),
    prod_compress S hn N hN i a hi h₂, map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm,
    add_mul, pow_add]
  ring

theorem compress_gram (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j a b : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    {x : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) x)
    {k l : ℕ} (hk : k < n) (hl : l < n) :
    ⟪term S W hn N a b k x,term S W hn N a b l x⟫_ℂ =
    ((radius n:ℂ)^(a-i+(b-j)))^(k-l+(l-k)) *
    ⟪term S W hn N i j k x,term S W hn N i j l x⟫_ℂ := by
  rcases le_total l k with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,← pow_mul]
    exact compress_entry S W hn N hN hc hz hw hi hj hx hy hk h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,← pow_mul,← inner_conj_symm,
        compress_entry S W hn N hN hc hz hw hi hj hx hy hl h,
        map_mul,map_pow,Complex.conj_ofReal,inner_conj_symm]

end Bidisc

/-! Common-index estimate. On the kth nested subspace the remaining
quadratic forms agree, and their sum has norm at most 8. This suffices
for an embedding with constant 81. The proof uses a single trial vector
at each step and does not invoke a one-variable Carleson theorem. -/
namespace Bidisc
open Finset
open scoped InnerProductSpace

private theorem descent (m t a b d : ℝ) (hm : 1 ≤ m) (ht : t * (9*m) = 1)
    (ht0 : 0 ≤ t) (hd : m*b^2 ≤ 8*d^2) :
    (a+b)^2 + 81 * (((1-t)*d)^2 + (m-1)*(a+t*b)^2) ≤
      81 * (d^2 + m*a^2) := by
  have ht1 : t ≤ 1 := by nlinarith
  have hgain := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 2*t-t^2 by nlinarith)
  have hy : (a+t*b)^2 ≤ (1+8*t)*a^2 + (t^2+t/8)*b^2 := by
    nlinarith only [mul_nonneg ht0 (sq_nonneg (8*a-b))]
  have hl := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hm)
  have h1 : (m-1)*(1+8*t) = m-1/9-8*t := by linarith
  have h2 : (2*t-t^2)*m/8 - (m-1)*(t^2+t/8) = 1/72+t^2 := by
    nlinarith only [ht, congrArg (fun x => x*t) ht]
  nlinarith only [hgain, hl, congrArg (fun x => x*a^2) h1, congrArg (fun x => x*b^2) h2,
    sq_nonneg (8*a-b), mul_nonneg ht0 (sq_nonneg a), sq_nonneg (t*b)]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem nested_step (T : E →ₗ[ℂ] F) (R : Submodule ℂ E) (g x y : E)
    (hx : x ∈ R) (hy : y ∈ R) (hp : ∀ v ∈ R, ⟪g-x,v⟫_ℂ = 0)
    (m : ℝ) (hm : 1 ≤ m) (bound : ∀ v ∈ R, m * ‖T v‖^2 ≤ 8 * ‖v‖^2) :
    ∃ z ∈ R, ‖T x‖^2 + 81 * (‖g-z‖^2 + (m-1)*‖T z‖^2) ≤
      81 * (‖g-y‖^2 + m*‖T y‖^2) := by
  let t := 1/(9*m)
  have ht : t * (9*m) = 1 := div_mul_cancel₀ _ (by linarith)
  have ht0 : 0 ≤ t := div_nonneg zero_le_one (by linarith)
  have ht1 : t ≤ 1 := by nlinarith
  let z := y + (t:ℂ) • (x-y)
  have hv := R.sub_mem hx hy
  have hz : z ∈ R := R.add_mem hy (R.smul_mem _ hv)
  refine ⟨z,hz,?_⟩
  have pyth (w : E) (hw : w ∈ R) : ‖g-w‖^2 = ‖g-x‖^2 + ‖x-w‖^2 := by
    have H := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hp (x-w) (R.sub_mem hx hw))
    rw [sub_add_sub_cancel] at H
    simpa only [sq] using H
  have hz' : ‖x-z‖ = (1-t)*‖x-y‖ := by
    have H : x-z = ((1-t:ℝ):ℂ) • (x-y) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      unfold z
      abel
    rw [H,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have htx : ‖T x‖ ≤ ‖T y‖ + ‖T (x-y)‖ := by
    simpa only [← map_add, add_sub_cancel] using norm_add_le (T y) (T (x-y))
  have htz : ‖T z‖ ≤ ‖T y‖ + t*‖T (x-y)‖ := by
    unfold z
    rw [map_add, map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  have H := descent m t ‖T y‖ ‖T (x-y)‖ ‖x-y‖ hm ht ht0 (bound _ hv)
  rw [pyth z hz, pyth y hy, hz']
  linarith only [H, pow_le_pow_left₀ (norm_nonneg _) htx 2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htz 2) (sub_nonneg.mpr hm)]

/-- The diagonal tail hypothesis is precisely what the replacement of
densities gives on one nested family of rectangles. -/
theorem nested_embedding (n : ℕ) (T : ℕ → E →ₗ[ℂ] F) (R : ℕ → Submodule ℂ E)
    (nest : Monotone R) (g : E) (x : ℕ → E) (hx : ∀ i < n, x i ∈ R i)
    (projx : ∀ i < n, ∀ v ∈ R i, ⟪g-x i,v⟫_ℂ = 0)
    (same : ∀ i < n, ∀ j ∈ Ico i n, ∀ v ∈ R i, ‖T j v‖^2 = ‖T i v‖^2)
    (test : ∀ i < n, ∀ v ∈ R i, ∑ j ∈ Ico i n, ‖T j v‖^2 ≤ 8*‖v‖^2) :
    ∑ i ∈ range n, ‖T i (x i)‖^2 ≤ 81 * ‖g‖^2 := by
  have tail (i : ℕ) (hi : i < n) (v : E) (hv : v ∈ R i) :
      ∑ j ∈ Ico i n, ‖T j v‖^2 = (↑(n-i):ℝ)*‖T i v‖^2 := by
    rw [sum_congr rfl (fun j hj => same i hi j hj v hv),
      sum_const, Nat.card_Ico, nsmul_eq_mul]
  have claim (i : ℕ) (hi : i ≤ n) : ∃ y ∈ R i,
      (∑ j ∈ range i, ‖T j (x j)‖^2) +
        81 * (‖g-y‖^2 + ∑ j ∈ Ico i n, ‖T j y‖^2) ≤ 81 * ‖g‖^2 := by
    induction i with
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | succ i ih =>
      have lt : i < n := hi
      obtain ⟨y,hy,H⟩ := ih lt.le
      obtain ⟨z,hz,hstep⟩ := nested_step (T i) (R i) g (x i) y (hx i lt) hy
        (projx i lt) (↑(n-i):ℝ) (by exact_mod_cast (show 1 ≤ n-i by omega))
        (fun v hv => (tail i lt v hv).symm.trans_le (test i lt v hv))
      refine ⟨z,nest (Nat.le_succ i) hz,?_⟩
      have tl : ∑ j ∈ Ico (i+1) n, ‖T j z‖^2 = (↑(n-i)-1:ℝ)*‖T i z‖^2 := by
        rw [sum_congr rfl (fun j hj => same i lt j (mem_Ico.mpr
          ⟨by have := (mem_Ico.mp hj).1; omega, (mem_Ico.mp hj).2⟩) z hz),
          sum_const, Nat.card_Ico, nsmul_eq_mul, ← Nat.sub_sub,
          Nat.cast_sub (by omega : 1 ≤ n-i), Nat.cast_one]
      rw [sum_range_succ, tl]
      rw [tail i lt y hy] at H
      linarith only [H,hstep]
  obtain ⟨y,_,H⟩ := claim n le_rfl
  simp only [Ico_self, sum_empty, add_zero] at H
  linarith [sq_nonneg ‖g-y‖]

end Bidisc

namespace Bidisc
open Finset
open scoped InnerProductSpace

theorem geometric_row (q : ℝ) (hq : 0 ≤ q) (hl : q ≤ 1) {n k : ℕ} (hk : k < n) :
    (1-q) * (∑ l ∈ range n, q^(k-l+(l-k))) ≤ 2 := by
  let f (l : ℕ) := q^(k-l+(l-k))
  have L : (∑ l ∈ range (k+1), f l) = ∑ l ∈ range (k+1), q^l := by
    rw [← sum_range_reflect (fun l => q^l) (k+1)]
    apply sum_congr rfl
    intro l h
    have := mem_range.mp h
    unfold f
    congr 1
    omega
  have R : (∑ l ∈ Ico k n, f l) = ∑ l ∈ range (n-k), q^l := by
    rw [sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro l _
    unfold f
    congr 1
    omega
  have H := sum_le_sum_of_subset_of_nonneg
      (show range k ⊆ range (k+1) from range_mono (Nat.le_succ k))
      (f := f) (by intros; unfold f; positivity)
  change (1-q)*(∑ l ∈ range n, f l) ≤ 2
  rw [← sum_range_add_sum_Ico f hk.le]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add H le_rfl) (sub_nonneg.mpr hl))
  rw [L, R, mul_add, mul_neg_geom_sum, mul_neg_geom_sum]
  linarith [pow_nonneg hq (k+1), pow_nonneg hq (n-k)]

theorem decay_row {n k d : ℕ} (hn : 0 < n) (hk : k < n) (hd : d ≤ n) :
    ((d:ℝ)+1) * (∑ l ∈ range n, (radius n ^ d)^(k-l+(l-k))) ≤ 8*n := by
  by_cases hd0 : d = 0
  · subst d
    simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let q := radius n ^ d
  let M := ∑ l ∈ range n, q^(k-l+(l-k))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 0 ≤ q := pow_nonneg (radius_pos n).le _
  have hM : 0 ≤ M := by unfold M; positivity
  have he : q = Real.exp (-((d:ℝ)/n)) := by
    unfold q radius
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have gap : (d:ℝ)/n/2 ≤ 1-q := by
    rw [he]
    exact exp_gap _ (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hd) hn'.le)
  have h : (d:ℝ)/n/2 * M ≤ 2 :=
    (mul_le_mul_of_nonneg_right gap hM).trans (geometric_row q hq
      (sub_nonneg.mp (le_trans (by positivity) gap)) hk)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by norm_num),
    div_le_iff₀ hn'] at h
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  change ((d:ℝ)+1)*M ≤ _
  nlinarith only [h, mul_le_mul_of_nonneg_right hd' hM]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S W : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

/-- Every pair with the same sum of indices has the same low-frequency
quadratic form. -/
theorem equal_forms (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j a b a' b' : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    (hi' : i ≤ a') (hj' : j ≤ b') (diag : a+b = a'+b')
    {x : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) x) :
    ‖rectangle S W hn N a b x‖^2 = ‖rectangle S W hn N a' b' x‖^2 := by
  apply mul_left_cancel₀ (show (n:ℝ)^2 ≠ 0 by positivity)
  unfold rectangle
  rw [kernel_norm _ _ _ hn, kernel_norm _ _ _ hn]
  congr 1
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro l hl
  have H := compress_gram S W hn N hN hc hz hw hi hj hx hy (mem_range.mp hk) (mem_range.mp hl)
  rw [show a-i+(b-j)=a'-i+(b'-j) by omega] at H
  exact H.trans (compress_gram S W hn N hN hc hz hw hi' hj' hx hy
    (mem_range.mp hk) (mem_range.mp hl)).symm

theorem tail_bound (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j a b d : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    (gap : a-i+(b-j)=d) (hd : d ≤ n)
    {x : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) x) :
    ((d:ℝ)+1) * ‖rectangle S W hn N a b x‖^2 ≤ 8*‖x‖^2 := by
  let Q (k l : ℕ) := ⟪term S W hn N a b k x,term S W hn N a b l x⟫_ℂ
  have hr := (radius_pos n).le
  have H (k : ℕ) (hk : k ∈ range n) :
      ((d:ℝ)+1)*‖∑ l ∈ range n, Q k l‖ ≤ 8*n*‖x‖^2 := by
    calc
      _ ≤ ((d:ℝ)+1)*∑ l ∈ range n, ‖Q k l‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((d:ℝ)+1)*∑ l ∈ range n, ((radius n^d)^(k-l+(l-k))*‖x‖^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro l hl
        unfold Q
        rw [compress_gram S W hn N hN hc hz hw hi hj hx hy (mem_range.mp hk) (mem_range.mp hl),
          gap, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (norm_inner_le_norm _ _).trans
        rw [LinearIsometry.norm_map,LinearIsometry.norm_map,sq]
      _ ≤ _ := by
        rw [← sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (decay_row hn (mem_range.mp hk) hd) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  unfold rectangle
  rw [mul_left_comm, kernel_norm _ _ _ hn]
  change ((d:ℝ)+1)*‖∑ k ∈ range n, ∑ l ∈ range n, Q k l‖ ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
  rw [mul_sum]
  apply le_trans (sum_le_sum H)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- For fixed i, j runs from 0 to n-i-1. The input to each kernel
is the orthogonal projection of g onto the indicated low-frequency
subspace. The subspaces can be smaller than the full rectangles. -/
theorem common_index (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) (i : ℕ) (g : E) (R : ℕ → Submodule ℂ E) (nest : Monotone R)
    (low : ∀ j < n-i, ∀ v ∈ R j, Low S (N^(i+1)) v ∧ Low W (N^(j+1)) v)
    (x : ℕ → E) (hx : ∀ j < n-i, x j ∈ R j)
    (hp : ∀ j < n-i, ∀ v ∈ R j, ⟪g-x j,v⟫_ℂ = 0) :
    ∑ j ∈ range (n-i), ‖rectangle S W hn N (n-1-j) j (x j)‖^2 ≤ 81*‖g‖^2 := by
  let T (j : ℕ) := rectangle S W hn N (n-1-j) j
  have same (j : ℕ) (hj : j < n-i) (k : ℕ) (hk : k ∈ Ico j (n-i)) (v : E) (hv : v ∈ R j) :
      ‖T k v‖^2 = ‖T j v‖^2 := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    obtain ⟨h₁,h₂⟩ := low j hj v hv
    exact equal_forms S W hn N hN hc hz hw (by omega : i ≤ n-1-k) hl
      (by omega : i ≤ n-1-j) le_rfl (by omega) h₂ h₁
  apply nested_embedding (n-i) T R nest g x hx hp same
  intro j hj v hv
  obtain ⟨h₁,h₂⟩ := low j hj v hv
  rw [sum_congr rfl (fun k hk => same j hj k hk v hv),sum_const,Nat.card_Ico,nsmul_eq_mul,
    show n-i-j = n-i-j-1+1 by omega, Nat.cast_succ]
  exact tail_bound S W hn N hN hc hz hw (by omega : i ≤ n-1-j) (le_refl j)
    (by omega : n-1-j-i+(j-j)=n-i-j-1) (by omega) h₂ h₁

end Bidisc

/-! Expansion by mixed finite differences. Indices start at zero. -/
namespace Bidisc
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def stripX (X : ℕ → ℕ → E) (i j : ℕ) := ∑ b ∈ range j, X i b
def stripY (X : ℕ → ℕ → E) (i j : ℕ) := ∑ a ∈ range i, X a j
def box (X : ℕ → ℕ → E) (i j : ℕ) := ∑ a ∈ range i, stripX X a j

theorem grid_cell (p x y z : E) (hz : ⟪p,z⟫_ℂ = 0) :
    ‖p+x+y+z‖^2 - ‖p+y‖^2 - (‖p+x‖^2 - ‖p‖^2) =
    (‖x+z‖^2-‖x‖^2) + (‖y+z‖^2-‖y‖^2) +
      (2 * (⟪x,y⟫_ℂ).re - ‖z‖^2) := by
  simp only [norm_add_sq (𝕜 := ℂ), inner_add_left, hz, map_add, map_zero,
    RCLike.re_to_complex, Complex.add_re, Complex.zero_re]
  ring

theorem mixed_sum (A : ℕ → ℕ → ℝ) (h0 : ∀ i, A i 0 = 0) (h1 : ∀ j, A 0 j = 0)
    (a b : ℕ) :
    (∑ i ∈ range a, ∑ j ∈ range b,
      (A (i+1) (j+1) - A i (j+1) - (A (i+1) j - A i j))) = A a b := by
  have H (i : ℕ) := sum_range_sub (fun j => A (i+1) j - A i j) b
  simp only [h0, sub_zero] at H
  simp_rw [H]
  rw [sum_range_sub (fun i => A i b), h1, sub_zero]

theorem grid_bound (T : E →ₗ[ℂ] E) (X : ℕ → ℕ → E) (a b : ℕ)
    (orth : ∀ i < a, ∀ j < b, ⟪T (box X i j), T (X i j)⟫_ℂ = 0) :
    ‖T (box X a b)‖^2 ≤
      (∑ i ∈ range a, ‖T (stripX X i b)‖^2) +
      (∑ j ∈ range b, ‖T (stripY X a j)‖^2) +
      ∑ i ∈ range a, ∑ j ∈ range b, 2 * ‖⟪T (stripX X i j),T (stripY X i j)⟫_ℂ‖ := by
  let A (i j : ℕ) := ‖T (box X i j)‖^2
  let B (i j : ℕ) := ‖T (stripX X i j)‖^2
  let C (i j : ℕ) := ‖T (stripY X i j)‖^2
  let D (i j : ℕ) := 2 * ‖⟪T (stripX X i j),T (stripY X i j)⟫_ℂ‖
  have bx (i j : ℕ) : box X (i+1) j = box X i j + stripX X i j := sum_range_succ _ _
  have by' (i j : ℕ) : box X i (j+1) = box X i j + stripY X i j := by
    simp only [box,stripX,stripY,sum_range_succ,sum_add_distrib]
  have h (i : ℕ) (hi : i ∈ range a) (j : ℕ) (hj : j ∈ range b) :
      A (i+1) (j+1) - A i (j+1) - (A (i+1) j - A i j) ≤
      (B i (j+1) - B i j) + (C (i+1) j - C i j) + D i j := by
    have H := grid_cell _ (T (stripX X i j)) (T (stripY X i j)) _ (orth i (mem_range.mp hi) j (mem_range.mp hj))
    unfold A B C D
    rw [by', bx, by', show stripY X (i+1) j = stripY X i j + X i j from sum_range_succ _ _,
       show stripX X i (j+1) = stripX X i j + X i j from sum_range_succ _ _]
    simp only [map_add, ← add_assoc]
    rw [H]
    linarith only [Complex.re_le_norm ⟪T (stripX X i j),T (stripY X i j)⟫_ℂ,
      sq_nonneg ‖T (X i j)‖]
  have H := sum_le_sum (s := range a) (fun i hi => sum_le_sum (h i hi))
  rw [mixed_sum A (by simp [A,box,stripX]) (by simp [A,box]) a b] at H
  simp only [sum_add_distrib] at H
  have hb (i : ℕ) := sum_range_sub (B i) b
  have hc (j : ℕ) := sum_range_sub (fun i => C i j) a
  have b0 (i : ℕ) : B i 0 = 0 := by simp [B,stripX]
  have c0 (j : ℕ) : C 0 j = 0 := by simp [C,stripY]
  rw [sum_comm (f := fun i j => C (i+1) j - C i j)] at H
  simp only [hb,hc,b0,c0,sub_zero] at H
  exact H

end Bidisc
namespace Bidisc
open Finset

theorem clip (m n : ℕ) (hm : m ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ range m, f i = ∑ i ∈ range n, if i < m then f i else 0 := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_range,mem_filter]
  omega

theorem alongX (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ range n, ∑ i ∈ range (a+1), f i (n-1-a) =
      ∑ i ∈ range n, ∑ b ∈ range (n-i), f i b := by
  trans ∑ a ∈ range n, ∑ i ∈ range n, if i < a+1 then f i (n-1-a) else 0
  · apply sum_congr rfl
    intro a ha
    exact clip _ _ (mem_range.mp ha) _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_range_reflect _ n, clip _ n (Nat.sub_le n i)]
  apply sum_congr rfl
  intro a ha
  have hh := mem_range.mp ha
  rw [show n-1-(n-1-a)=a by omega]
  split_ifs <;> first | rfl | omega

theorem alongY (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ range n, ∑ j ∈ range (n-a), f j a =
      ∑ j ∈ range n, ∑ a ∈ range (n-j), f j a := by
  trans ∑ a ∈ range n, ∑ j ∈ range n, if j < n-a then f j a else 0
  · apply sum_congr rfl
    intro a _
    exact clip _ _ (Nat.sub_le n a) _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [clip _ n (Nat.sub_le n j)]
  apply sum_congr rfl
  intro a _
  split_ifs <;> first | rfl | omega

theorem alongBoth (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ range n, ∑ i ∈ range (a+1), ∑ j ∈ range (n-a), f a i j =
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ a ∈ Ico i (n-j), f a i j := by
  let G (a i j : ℕ) := if i ≤ a ∧ a < n-j then f a i j else 0
  trans ∑ a ∈ range n, ∑ i ∈ range n, ∑ j ∈ range n, G a i j
  · apply sum_congr rfl
    intro a ha
    rw [clip (a+1) n (mem_range.mp ha)]
    apply sum_congr rfl
    intro i _
    by_cases h : i < a+1
    · rw [if_pos h, clip (n-a) n (Nat.sub_le _ _)]
      apply sum_congr rfl
      intro j _
      unfold G
      split_ifs <;> first | rfl | omega
    · simp [G,h,show ¬i ≤ a by omega]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold G
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_filter,mem_range,mem_Ico]
  omega

end Bidisc
namespace Bidisc
open Finset
open scoped InnerProductSpace

/-- Each positive difference k-l occurs at most n times. -/
theorem count_modes (n : ℕ) (g : ℕ → ℝ) (hg : ∀ t, 0 ≤ g t) (f : ℕ → ℕ → ℝ)
    (diag : ∀ k < n, ∀ l < n, k ≤ l → f k l = 0)
    (upper : ∀ k < n, ∀ l < k, f k l = g (k-l-1)) :
    ∑ k ∈ range n, ∑ l ∈ range n, f k l ≤ n * ∑ t ∈ range (n-1), g t := by
  calc
    _ ≤ ∑ _k ∈ range n, ∑ t ∈ range (n-1), g t := by
      apply sum_le_sum
      intro k hk
      have h := mem_range.mp hk
      rw [← sum_range_add_sum_Ico (f k) h.le, sum_eq_zero
        (s := Ico k n) (fun l hl => diag k h l (mem_Ico.mp hl).2 (mem_Ico.mp hl).1),add_zero]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega : k ≤ n-1)) (fun t _ _ => hg t))
      rw [← sum_range_reflect g k]
      apply sum_le_sum
      intro l hl
      rw [upper k h l (mem_range.mp hl),show k-l-1=k-1-l by omega]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem kernel_pair (A B : Iso E) (n : ℕ) (hn : 0 < n) (x y : E) :
    (n:ℝ)^2 * ‖⟪kernel A B n x,kernel A B n y⟫_ℂ‖ ≤
    ∑ k ∈ range n, ∑ l ∈ range n, ‖⟪atom A B n k x,atom A B n l y⟫_ℂ‖ := by
  unfold kernel
  rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,
      norm_mul,norm_mul,Complex.norm_conj,norm_inv,Complex.norm_natCast,
      LinearMap.sum_apply,LinearMap.sum_apply,← mul_assoc,← mul_assoc]
  have h : (n:ℝ)^2 * (n:ℝ)⁻¹ * (n:ℝ)⁻¹ = 1 := by field_simp; ring
  rw [h,one_mul,sum_inner]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [inner_sum]
  exact norm_sum_le _ _

variable [CompleteSpace E] (S W : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

noncomputable def moment (i j s : ℕ) (x y : E) :=
  ⟪(product S hn N i ^ s) x,(product W hn N j ^ s) y⟫_ℂ

theorem upper_modes (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j a b : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    {x y : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) y)
    (h₀ : ∀ s, moment S W hn N a b s y x = 0) :
    ‖⟪rectangle S W hn N a b x,rectangle S W hn N a b y⟫_ℂ‖ ≤
    (∑ t ∈ range (n-1), Real.exp (-((t:ℝ)+1)/n)^(a-i+(b-j)) *
      ‖moment S W hn N i j (t+1) x y‖) / n := by
  let f (k l : ℕ) := ‖⟪term S W hn N a b k x,term S W hn N a b l y⟫_ℂ‖
  let g (t : ℕ) := Real.exp (-((t:ℝ)+1)/n)^(a-i+(b-j)) * ‖moment S W hn N i j (t+1) x y‖
  have H (k : ℕ) (_ : k < n) (l : ℕ) (hl : l < n) (hkl : k ≤ l) : f k l = 0 := by
    unfold f term
    rw [norm_inner_symm, gram_entry (prod_commute S W hn N hc a b) hl hkl,
       show ⟪(product S hn N a ^ (l-k)) y,(product W hn N b ^ (l-k)) x⟫_ℂ = 0 from h₀ _, norm_zero]
  have Hu (k : ℕ) (hk : k < n) (l : ℕ) (hl : l < k) : f k l = g (k-l-1) := by
    unfold f g
    rw [compress_entry S W hn N hN hc hz hw hi hj hx hy hk hl.le, norm_mul,
      norm_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radius_pos n).le,
      Nat.cast_sub (by omega : 1 ≤ k-l),Nat.cast_one,sub_add_cancel, Nat.sub_add_cancel (by omega : 1 ≤ k-l)]
    unfold term
    have Hexp : (radius n)^((a-i+(b-j))*(k-l)) =
        Real.exp (-(↑(k-l):ℝ)/n)^(a-i+(b-j)) := by
      rw [Nat.mul_comm, pow_mul]
      unfold radius
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [Hexp,gram_entry (prod_commute S W hn N hc i j) hk hl.le]
    rfl
  have HB := (kernel_pair (product S hn N a) (product W hn N b) n hn x y).trans
    (count_modes n g (fun t => by unfold g; positivity) f H Hu)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^2 by positivity)
  apply HB.trans
  exact le_of_eq (by unfold g; field_simp; ring)

theorem diagonal_modes (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j : ℕ} {x y : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) y)
    (h₀ : ∀ a b s, moment S W hn N a b s y x = 0) :
    ∑ a ∈ Ico i (n-j), 2 * ‖⟪rectangle S W hn N a (n-1-a) y,
      rectangle S W hn N a (n-1-a) x⟫_ℂ‖ ≤
    ∑ t ∈ range (n-1), coeff n (t+1) (i+1) (j+1) *
      (2 * ‖moment S W hn N i j (t+1) x y‖) := by
  by_cases h : i+j < n
  · let d := n-1-i-j
    let g (t : ℕ) := Real.exp (-((t:ℝ)+1)/n)^d * ‖moment S W hn N i j (t+1) x y‖
    calc
      _ ≤ ∑ _a ∈ Ico i (n-j), 2 * ((∑ t ∈ range (n-1), g t) / n) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hl,hu⟩ := mem_Ico.mp ha
        rw [norm_inner_symm]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have H := upper_modes S W hn N hN hc hz hw hl (by omega : j ≤ n-1-a) hx hy
          (h₀ a (n-1-a))
        rw [show a-i+(n-1-a-j) = d by unfold d; omega] at H
        exact H
      _ = _ := by
        rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show n-j-i=d+1 by unfold d; omega,
          Nat.cast_succ,sum_div,mul_sum,mul_sum]
        apply sum_congr rfl
        intro t _
        unfold coeff g
        rw [if_pos (by omega : i+1+(j+1) ≤ n+1)]
        dsimp only
        rw [show n+1-(i+1+(j+1))=d by unfold d; omega, Nat.cast_succ]
        ring
  · have H : Ico i (n-j) = ∅ := Ico_eq_empty_of_le (by omega)
    simp [H, coeff, show ¬i+1+(j+1) ≤ n+1 by omega]

end Bidisc

/-! Reassembling the square before the Fourier-coordinate identifications. -/
namespace Bidisc
open Finset Filter
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S W : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

theorem rectangle_swap (hc : Commute S W) (a b : ℕ) :
    rectangle S W hn N a b = rectangle W S hn N b a := by
  unfold rectangle kernel
  congr 1
  rw [← sum_range_reflect _ n]
  apply sum_congr rfl
  intro k hk
  have H := mem_range.mp hk
  unfold atom
  rw [show n-1-(n-1-k)=k by omega, ((prod_commute S W hn N hc a b).pow_pow (n-1-k) k).eq]

/-- Hypotheses for one row of a grid. The estimates on the truncated
kernels are consequences, not fields of this structure. -/
structure RowData (i : ℕ) (g : E) (x : ℕ → E) where
  space : ℕ → Submodule ℂ E
  nested : Monotone space
  low : ∀ j < n-i, ∀ v ∈ space j, Low S (N^(i+1)) v ∧ Low W (N^(j+1)) v
  mem : ∀ j < n-i, x j ∈ space j
  orth : ∀ j < n-i, ∀ v ∈ space j, ⟪g-x j,v⟫_ℂ = 0

noncomputable def gridSquare (X : ℕ → ℕ → E) :=
  ∑ a ∈ range n, ‖rectangle S W hn N a (n-1-a) (box X (a+1) (n-a))‖^2

theorem grid_sum (hN : 0 < N) (hc : Commute S W) (hz : Separate S W) (hw : Separate W S)
    (X : ℕ → ℕ → E) (G H : ℕ → E)
    (rx : ∀ i < n, RowData S W (n := n) N i (G i) (fun b => stripX X i (b+1)))
    (ry : ∀ j < n, RowData W S (n := n) N j (H j) (fun i => stripY X (i+1) j))
    (orth : ∀ a < n, ∀ i ≤ a, ∀ j < n-a,
      ⟪rectangle S W hn N a (n-1-a) (box X i j),rectangle S W hn N a (n-1-a) (X i j)⟫_ℂ = 0)
    (van : ∀ i < n, ∀ j < n, ∀ a b s, moment S W hn N a b s (stripX X i j) (stripY X i j) = 0)
    (lo : ∀ i < n, ∀ j < n,
      Low W (N^(j+1)) (stripY X i j) ∧ Low S (N^(i+1)) (stripX X i j)) :
    gridSquare S W hn N X ≤
      81 * (∑ i ∈ range n, ‖G i‖^2) + 81 * (∑ j ∈ range n, ‖H j‖^2) +
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range (n-1),
        coeff n (t+1) (i+1) (j+1) *
        (2 * ‖moment S W hn N i j (t+1) (stripY X i j) (stripX X i j)‖) := by
  let T (a : ℕ) := rectangle S W hn N a (n-1-a)
  let A (i b : ℕ) := ‖rectangle S W hn N (n-1-b) b (stripX X i (b+1))‖^2
  let B (j a : ℕ) := ‖T a (stripY X (a+1) j)‖^2
  let D (a i j : ℕ) := 2 * ‖⟪T a (stripX X i j),T a (stripY X i j)⟫_ℂ‖
  calc
    _ ≤ ∑ a ∈ range n, ((∑ i ∈ range (a+1), A i (n-1-a)) +
        (∑ j ∈ range (n-a), B j a) + ∑ i ∈ range (a+1), ∑ j ∈ range (n-a), D a i j) := by
      apply sum_le_sum
      intro a ha
      have ha' := mem_range.mp ha
      unfold A
      rw [show n-1-(n-1-a)=a by omega,show n-1-a+1=n-a by omega]
      exact grid_bound (T a) X (a+1) (n-a) (fun i hi => orth a ha' i (Nat.le_of_lt_succ hi))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, alongX n A, alongY n B, alongBoth]
      apply add_le_add
      · apply add_le_add
        · rw [mul_sum]
          apply sum_le_sum
          intro i hi
          let r := rx i (mem_range.mp hi)
          have h := common_index S W hn N hN hc hz hw i (G i) r.space r.nested r.low
            (fun b => stripX X i (b+1)) r.mem r.orth
          exact h
        · rw [mul_sum]
          apply sum_le_sum
          intro j hj
          let r := ry j (mem_range.mp hj)
          have h := common_index W S hn N hN hc.symm hw hz j (H j) r.space r.nested r.low
            (fun i => stripY X (i+1) j) r.mem r.orth
          simp only [B,T,rectangle_swap S W hn N hc]
          exact h
      · apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        have h := lo i (mem_range.mp hi) j (mem_range.mp hj)
        exact diagonal_modes S W hn N hN hc hz hw h.1 h.2
          (van i (mem_range.mp hi) j (mem_range.mp hj))

end Bidisc

/-! Identification of the mixed products by a coefficient calculation.
No tensor-product completion is needed. -/
namespace Bidisc
open Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
def cyclic := (Submodule.span ℂ (Set.range (fun j : ℕ => (S^j) u))).topologicalClosure

theorem cyclic_invariant (T : Iso E) (h : ∀ j : ℕ, T ((S^j) u) ∈ cyclic S u) :
    ∀ x ∈ cyclic S u, T x ∈ cyclic S u := by
  let V := (cyclic S u).comap T.toLinearMap
  have H : cyclic S u ≤ V := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact h j
    · exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  exact fun _ hx => H hx

theorem basis_cyclic (j : ℕ) : (S^j) u ∈ cyclic S u :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self j))

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n) (N : ℕ)

theorem cyclic_factor (d : ℕ) : ∀ x ∈ cyclic S u, factor S hn d x ∈ cyclic S u := by
  apply cyclic_invariant
  intro j
  let x := (S^j) u
  have hx : x ∈ pol S u (j+1) :=
    Submodule.subset_span (Set.mem_range.mpr ⟨⟨j,by omega⟩,rfl⟩)
  choose y hy he using (fun L => truncate_factor S u (radius_pos n).le
    (factor_formula S hn d) L (j+1) x hx)
  have lim : Tendsto y atTop (𝓝 (factor S hn d x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (radius_pos n).le
      (radius_lt hn)).mul_const ‖x‖
    rw [zero_mul] at H
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (norm_sub_rev _ _).trans_le (he i)) H
  apply IsClosed.mem_of_tendsto (Submodule.isClosed_topologicalClosure _) lim
  apply Eventually.of_forall
  intro i
  have h : pol S u (j+1+i*d) ≤ cyclic S u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact basis_cyclic S u a.val
  exact h (hy i)

theorem cyclic_prod (i : ℕ) : ∀ x ∈ cyclic S u, product S hn N i x ∈ cyclic S u := by
  induction i with
  | zero =>
    apply cyclic_invariant
    intro j
    have H := basis_cyclic S u (j+1)
    rw [pow_succ'] at H
    exact H
  | succ i ih =>
    rw [product]
    exact fun x hx => cyclic_factor S u hn _ _ (ih x hx)

omit [CompleteSpace E] in
theorem coordinate (hc : Commute S W) (hw : ∀ x, ⟪u,W x⟫_ℂ = 0)
    (hz : Separate W S) (unit : ‖u‖ = 1) (b c : ℕ) (x y : E)
    (hx : Low W 1 x) (hy : y ∈ cyclic W u) :
    ⟪(W^b) x,(S^c) y⟫_ℂ = ⟪x,(S^c) u⟫_ℂ * ⟪(W^b) u,y⟫_ℂ := by
  let V : Set E := {v | ⟪(W^b) x,(S^c) v⟫_ℂ = ⟪x,(S^c) u⟫_ℂ * ⟪(W^b) u,v⟫_ℂ}
  have closed : IsClosed V := isClosed_eq (continuous_const.inner (S^c).continuous)
    (continuous_const.mul (continuous_const.inner continuous_id))
  apply (closure_minimal _ closed : closure (↑(Submodule.span ℂ
    (Set.range (fun j : ℕ => (W^j) u))) : Set E) ⊆ V) hy
  intro z h
  change ⟪(W^b) x,(S^c) z⟫_ℂ = ⟪x,(S^c) u⟫_ℂ * ⟪(W^b) u,z⟫_ℂ
  induction h using Submodule.span_induction with
  | zero => simp
  | add v w _ _ hv hw' => rw [map_add,inner_add_right,hv,hw',inner_add_right,mul_add]
  | smul a v _ hv => rw [map_smul,inner_smul_right,hv,inner_smul_right]; ring
  | mem z h =>
    obtain ⟨j,rfl⟩ := h
    change ⟪(W^b) x,(S^c) ((W^j) u)⟫_ℂ = _
    rw [show (S^c) ((W^j) u) = (W^j) ((S^c) u) from DFunLike.congr_fun (hc.pow_pow c j).eq u]
    have hu : Low W 1 u := by unfold Low; rw [pow_one]; exact hw
    have hsc := low_power W S hz 1 c hu
    have H (v w : E) (hv : Low W 1 v) {a d : ℕ} (had : a < d) :
        ⟪(W^a) v,(W^d) w⟫_ℂ = 0 := by
      apply below W v _ had
      rw [show W = W^1 from (pow_one W).symm]
      exact hv
    rcases lt_trichotomy b j with h|h|h
    · rw [H _ _ hx h,H _ _ hu h,mul_zero]
    · subst j
      rw [LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,
        inner_self_eq_norm_sq_to_K,unit]
      simp
    · rw [inner_eq_zero_symm.mp (H _ x hsc h),inner_eq_zero_symm.mp (H u u hu h),mul_zero]

end Bidisc

namespace Bidisc
open Finset
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
structure Axes : Prop where
  commute : Commute S W
  left : Separate S W
  right : Separate W S
  unit : ‖u‖ = 1
  wu : ∀ x, ⟪u,S x⟫_ℂ = 0
  wv : ∀ x, ⟪u,W x⟫_ℂ = 0

def cutoff (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => N^(i+1)

def band (N i : ℕ) := Ico (cutoff N i) (cutoff N (i+1))
def plane (a b : ℕ) := (S^a) ((W^b) u)
def poly (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ a ∈ I, ∑ b ∈ J, f a b • plane S W u a b
def tile (N : ℕ) (f : ℕ → ℕ → ℂ) (i j : ℕ) := poly S W u (band N i) (band N j) f

theorem swap_axes (h : Axes S W u) : Axes W S u :=
  ⟨h.commute.symm,h.right,h.left,h.unit,h.wv,h.wu⟩

theorem cut_mono {N : ℕ} (hN : 0 < N) : Monotone (cutoff N) := by
  apply monotone_nat_of_le_succ
  rintro (_|k)
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right hN (Nat.le_succ (k+1))

theorem band_sum {N : ℕ} (hN : 0 < N) (i : ℕ) {G : Type*} [AddCommGroup G] (f : ℕ → G) :
    ∑ j ∈ range i, ∑ a ∈ band N j, f a = ∑ a ∈ range (cutoff N i), f a := by
  have H (j : ℕ) := sum_Ico_eq_sub f (cut_mono hN (Nat.le_succ j))
  unfold band
  simp_rw [H]
  rw [sum_range_sub (fun k => ∑ a ∈ range (cutoff N k), f a)]
  simp [cutoff]

theorem plane_swap (h : Axes S W u) (a b : ℕ) : plane S W u a b = plane W S u b a :=
  DFunLike.congr_fun (h.commute.pow_pow a b).eq u

theorem poly_swap (h : Axes S W u) (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    poly S W u I J f = poly W S u J I (transpose f) := by
  unfold poly transpose
  simp_rw [plane_swap S W u h]
  exact sum_comm

theorem stripX_eq (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ → ℂ) (i j : ℕ) :
    stripX (tile S W u N f) i j = poly S W u (band N i) (range (cutoff N j)) f := by
  unfold stripX tile poly
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact band_sum hN j _

theorem stripY_eq (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ → ℂ) (i j : ℕ) :
    stripY (tile S W u N f) i j = poly S W u (range (cutoff N i)) (band N j) f :=
  band_sum hN i (fun a => ∑ b ∈ band N j, f a b • plane S W u a b)

theorem box_eq (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ → ℂ) (i j : ℕ) :
    box (tile S W u N f) i j =
      poly S W u (range (cutoff N i)) (range (cutoff N j)) f := by
  unfold box
  simp_rw [stripX_eq S W u N hN]
  exact band_sum hN i (fun a => ∑ b ∈ range (cutoff N j), f a b • plane S W u a b)

theorem plane_low (h : Axes S W u) (a b m : ℕ) (ha : a < m) :
    Low S m (plane S W u a b) := by
  rw [plane_swap S W u h]
  exact low_power S W h.left m b (below S u h.wu ha)

theorem plane_ortho (h : Axes S W u) :
    Orthonormal ℂ (fun p : ℕ × ℕ => plane S W u p.1 p.2) := by
  constructor
  · intro p
    simp [plane,h.unit]
  · rintro ⟨a,b⟩ ⟨c,d⟩ hne
    change ⟪plane S W u a b,plane S W u c d⟫_ℂ = 0
    rcases lt_trichotomy a c with h'|h'|h'
    · exact plane_low S W u h a b c h' ((W^d) u)
    · subst c
      unfold plane
      rw [LinearIsometry.inner_map_map]
      exact (powers_ortho W u h.unit h.wv).inner_eq_zero (show b ≠ d by intro e; exact hne (by rw [e]))
    · exact inner_eq_zero_symm.mp (plane_low S W u h c d a h' ((W^b) u))

theorem poly_norm (h : Axes S W u) (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    ‖poly S W u I J f‖^2 = ∑ a ∈ I, ∑ b ∈ J, ‖f a b‖^2 := by
  let c (p : ℕ × ℕ) := f p.1 p.2
  have H := (plane_ortho S W u h).inner_sum c c (I ×ˢ J)
  apply Complex.ofReal_injective
  erw [Complex.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (poly S W u I J f)]
  simp only [sum_product] at H
  refine H.trans ?_
  simp only [Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end Bidisc
namespace Bidisc
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
def rectSpace (I J : Finset ℕ) := Submodule.span ℂ
  ((fun p : ℕ × ℕ => plane S W u p.1 p.2) '' (↑(I ×ˢ J) : Set (ℕ × ℕ)))

theorem poly_mem (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    poly S W u I J f ∈ rectSpace S W u I J := by
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

theorem poly_coeff (h : Axes S W u) {I J : Finset ℕ} (f : ℕ → ℕ → ℂ)
    {a b : ℕ} (ha : a ∈ I) (hb : b ∈ J) :
    ⟪plane S W u a b,poly S W u I J f⟫_ℂ = f a b := by
  unfold poly
  rw [inner_sum, sum_eq_single_of_mem a ha]
  · rw [inner_sum, sum_eq_single_of_mem b hb]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K,
        (plane_ortho S W u h).norm_eq_one (a,b)]
      simp
    · intro j _ hj
      rw [inner_smul_right, (plane_ortho S W u h).inner_eq_zero
        (show (a,b) ≠ (a,j) by simp [Ne.symm hj]),mul_zero]
  · intro i _ hi
    rw [inner_sum]
    apply sum_eq_zero
    intro j _
    rw [inner_smul_right, (plane_ortho S W u h).inner_eq_zero
      (show (a,b) ≠ (i,j) by simp [Ne.symm hi]),mul_zero]

theorem rect_low (h : Axes S W u) {I J : Finset ℕ} {a b : ℕ}
    (hi : ∀ i ∈ I, i < a) (hj : ∀ j ∈ J, j < b)
    {v : E} (hv : v ∈ rectSpace S W u I J) : Low S a v ∧ Low W b v := by
  unfold rectSpace at hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := hz
    obtain ⟨hi',hj'⟩ := mem_product.mp hij
    exact ⟨plane_low S W u h i j a (hi _ hi'), by
      change Low W b (plane S W u i j)
      rw [plane_swap S W u h]
      exact plane_low W S u (swap_axes S W u h) j i b (hj _ hj')⟩
  | zero => exact ⟨fun _ => inner_zero_left _,fun _ => inner_zero_left _⟩
  | add v w _ _ hv hw =>
    constructor <;> intro t
    · rw [inner_add_left,hv.1,hw.1,add_zero]
    · rw [inner_add_left,hv.2,hw.2,add_zero]
  | smul c v _ hv =>
    constructor <;> intro t
    · rw [inner_smul_left,hv.1,mul_zero]
    · rw [inner_smul_left,hv.2,mul_zero]

def fullRow (N n : ℕ) (f : ℕ → ℕ → ℂ) (i : ℕ) :=
  poly S W u (band N i) (range (N^n)) f

theorem fullRow_mass (h : Axes S W u) {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (f : ℕ → ℕ → ℂ) :
    ∑ i ∈ range n, ‖fullRow S W u N n f i‖^2 = mass (N^n) f := by
  simp only [fullRow,poly_norm S W u h]
  rw [band_sum hN n (fun a => ∑ b ∈ range (N^n), ‖f a b‖^2)]
  have he : cutoff N n = N^n := by cases n with
    | zero => omega
    | succ k => rfl
  rw [he]; rfl

noncomputable def polyRow (h : Axes S W u) {N n : ℕ} (hN : 0 < N)
    (f : ℕ → ℕ → ℂ) (i : ℕ) : RowData S W (n := n) N i (fullRow S W u N n f i)
      (fun j => poly S W u (band N i) (range (N^(j+1))) f) where
  space j := rectSpace S W u (band N i) (range (N^(j+1)))
  nested := by
    intro j k hj
    apply Submodule.span_mono
    apply Set.image_mono
    intro p hp
    have H := mem_product.mp hp
    exact mem_product.mpr ⟨H.1,range_mono (Nat.pow_le_pow_right hN (Nat.succ_le_succ hj)) H.2⟩
  low := fun _ _ _ hv => rect_low S W u h (fun _ ha => (mem_Ico.mp ha).2)
    (fun _ hb => mem_range.mp hb) hv
  mem := fun _ _ => poly_mem S W u _ _ f
  orth := by
    intro j hj v hv
    unfold rectSpace at hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := hz
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      apply inner_eq_zero_symm.mp
      unfold fullRow
      change ⟪plane S W u a b,_⟫_ℂ = 0
      rw [inner_sub_right,poly_coeff S W u h f ha
        (range_mono (Nat.pow_le_pow_right hN (by omega : j+1 ≤ n)) hb),
        poly_coeff S W u h f ha hb,sub_self]
    | zero => simp
    | add z w _ _ hz hw => rw [inner_add_right,hz,hw,add_zero]
    | smul c z _ hz => rw [inner_smul_right,hz,mul_zero]

end Bidisc
namespace Bidisc
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
theorem poly_high (m : ℕ) {I : Finset ℕ} (hi : ∀ a ∈ I, m ≤ a)
    (J : Finset ℕ) (f : ℕ → ℕ → ℂ) : ∃ v, poly S W u I J f = (S^m) v := by
  refine ⟨∑ a ∈ I, ∑ b ∈ J, f a b • (S^(a-m)) ((W^b) u),?_⟩
  rw [map_sum]
  apply sum_congr rfl
  intro a ha
  rw [map_sum]
  apply sum_congr rfl
  intro b _
  rw [map_smul]
  have H := Nat.add_sub_of_le (hi a ha)
  have he : (S^m) ((S^(a-m)) ((W^b) u)) = plane S W u a b := by
    change (S^m * S^(a-m)) ((W^b) u) = _
    rw [← pow_add,H]
    rfl
  rw [he]

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n) (N : ℕ)
theorem zero_moment (h : Axes S W u) {m : ℕ} (a b s : ℕ)
    {x y : E} (hx : ∃ v, x = (S^m) v) (hy : Low S m y) :
    moment S W hn N a b s x y = 0 := by
  obtain ⟨v,rfl⟩ := hx
  have H := low_power S _ (low_product S W hn N h.left b) m s hy
  unfold moment
  apply inner_eq_zero_symm.mp
  rw [show (product S hn N a ^ s) ((S^m) v) = (S^m) ((product S hn N a ^ s) v)
    from DFunLike.congr_fun ((product_commutes S hn N a).symm.pow_pow s m).eq v]
  exact H _

theorem zero_kernel (h : Axes S W u) (a b m l : ℕ)
    {x y : E} (hx : ∃ v, x = (S^m) v) (hy : Low S m y)
    (hx' : ∃ v, x = (W^l) v) (hy' : Low W l y) :
    ⟪rectangle S W hn N a b y,rectangle S W hn N a b x⟫_ℂ = 0 := by
  unfold rectangle kernel
  rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,
    LinearMap.sum_apply, LinearMap.sum_apply, sum_inner]
  suffices H : (∑ k ∈ range n, ⟪term S W hn N a b k y,
      ∑ j ∈ range n, term S W hn N a b j x⟫_ℂ) = 0 by
    change _ * (_ * (∑ k ∈ range n, ⟪term S W hn N a b k y,
      ∑ j ∈ range n, term S W hn N a b j x⟫_ℂ)) = 0
    rw [H,mul_zero,mul_zero]
  apply sum_eq_zero
  intro k hk
  rw [inner_sum]
  apply sum_eq_zero
  intro j hj
  unfold term
  rcases le_total k j with hkj|hkj
  · apply inner_eq_zero_symm.mp
    rw [gram_entry (prod_commute S W hn N h.commute a b) (mem_range.mp hj) hkj]
    exact zero_moment S W u hn N h a b (j-k) hx hy
  · rw [gram_entry (prod_commute S W hn N h.commute a b) (mem_range.mp hk) hkj]
    exact inner_eq_zero_symm.mp (zero_moment W S u hn N (swap_axes S W u h) b a (k-j) hx' hy')

theorem tiled_grid (h : Axes S W u) (hN : 0 < N) (f : ℕ → ℕ → ℂ) :
    gridSquare S W hn N (tile S W u N f) ≤ 162 * mass (N^n) f +
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range (n-1),
        coeff n (t+1) (i+1) (j+1) *
        (2 * ‖moment S W hn N i j (t+1) (stripY (tile S W u N f) i j)
          (stripX (tile S W u N f) i j)‖) := by
  have hs := swap_axes S W u h
  have H := grid_sum S W hn N hN h.commute h.left h.right (tile S W u N f)
    (fullRow S W u N n f) (fullRow W S u N n (transpose f))
  have rx (i : ℕ) (_ : i < n) : RowData S W (n := n) N i (fullRow S W u N n f i)
      (fun j => stripX (tile S W u N f) i (j+1)) := by
    simp only [stripX_eq S W u N hN,cutoff]
    exact polyRow S W u h hN f i
  have ry (j : ℕ) (_ : j < n) : RowData W S (n := n) N j (fullRow W S u N n (transpose f) j)
      (fun i => stripY (tile S W u N f) (i+1) j) := by
    simp only [stripY_eq S W u N hN,poly_swap S W u h,cutoff]
    exact polyRow W S u hs hN (transpose f) j
  specialize H rx ry
  rw [fullRow_mass S W u h hN hn,fullRow_mass W S u hs hN hn,
    show mass (N^n) (transpose f) = mass (N^n) f from sum_comm,← add_mul,
    show (81:ℝ)+81=162 by norm_num] at H
  apply H
  · intro a _ i _ j _
    rw [box_eq S W u N hN]
    have hl := rect_low S W u h (fun i hi => mem_range.mp hi) (fun j hj => mem_range.mp hj)
      (poly_mem S W u (range (cutoff N i)) (range (cutoff N j)) f)
    unfold tile
    apply zero_kernel S W u hn N h a (n-1-a) _ _ _ hl.1 _ hl.2
    · exact poly_high S W u _ (fun _ ha => (mem_Ico.mp ha).1) _ _
    · rw [poly_swap S W u h]
      exact poly_high W S u _ (fun _ ha => (mem_Ico.mp ha).1) _ _
  · intro i _ j _ a b s
    rw [stripX_eq S W u N hN,stripY_eq S W u N hN]
    apply zero_moment S W u hn N h a b s (m := cutoff N i)
    · exact poly_high S W u _ (fun _ ha => (mem_Ico.mp ha).1) _ _
    · exact (rect_low S W u h (fun _ hi => mem_range.mp hi)
        (fun _ hj => (mem_Ico.mp hj).2) (poly_mem S W u _ _ _)).1
  · intro i _ j _
    rw [stripX_eq S W u N hN,stripY_eq S W u N hN]
    exact ⟨(rect_low S W u h (fun _ hi => mem_range.mp hi) (fun _ hj => (mem_Ico.mp hj).2)
      (poly_mem S W u _ _ _)).2, (rect_low S W u h (fun _ hi => (mem_Ico.mp hi).2)
      (fun _ hj => mem_range.mp hj) (poly_mem S W u _ _ _)).1⟩

end Bidisc
namespace Bidisc
open Finset
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
    [CompleteSpace E] {n : ℕ} (hn : 0 < n) (N : ℕ)

theorem slice_cyclic (i s b : ℕ) (f : ℕ → ℕ → ℂ) :
    (product S hn N (i-1) ^ s) (slice S u N i f b) ∈ cyclic S u := by
  induction s with
  | zero =>
    rw [pow_zero]
    change slice S u N i f b ∈ cyclic S u
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (basis_cyclic S u j))
  | succ s ih =>
    rw [pow_succ']
    exact cyclic_prod S u hn N _ _ ih

theorem slice_side (h : Axes S W u) (i s b : ℕ) (f : ℕ → ℕ → ℂ) :
    Low W 1 ((product S hn N (i-1) ^ s) (slice S u N i f b)) := by
  apply low_power W _ (low_product W S hn N h.right _) _ _
  intro y
  rw [slice, sum_inner]
  apply sum_eq_zero
  intro j _
  have H : Low W 1 u := by unfold Low; rw [pow_one]; exact h.wv
  rw [inner_smul_left, low_power W S h.right 1 j H, mul_zero]

omit [CompleteSpace E] in
theorem slice_poly (i : ℕ) (J : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    poly S W u J (block N i) f = ∑ a ∈ J, (S^a) (slice W u N i (transpose f) a) := by
  unfold poly slice plane transpose
  simp only [map_sum,map_smul]

theorem mixed_identity (h : Axes S W u) (f : ℕ → ℕ → ℂ) (i j s : ℕ) :
    moment S W hn N (i-1) (j-1) s
      (poly S W u (range (N^(i-2))) (block N j) f)
      (poly S W u (block N i) (range (N^(j-2))) f)
    = pairing S W u hn N s f i j := by
  rw [poly_swap S W u h (block N i)]
  unfold moment pairing poly
  rw [map_sum,map_sum,inner_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_inner]
  apply sum_congr rfl
  intro a _
  let A := product S hn N (i-1)
  let B := product W hn N (j-1)
  unfold entry slice transpose
  simp only [map_sum,map_smul,inner_sum,sum_inner,inner_smul_left,inner_smul_right,
    map_mul, inner_conj_symm, mul_sum, sum_mul]
  change (∑ c ∈ block N i, ∑ d ∈ block N j, _) = _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  have hx : Low W 1 ((A^s) ((S^a) u)) := by
    have H : Low W 1 u := by unfold Low; rw [pow_one]; exact h.wv
    exact low_power W A (low_product W S hn N h.right _) 1 s (low_power W S h.right 1 a H)
  have hy : (B^s) ((W^b) u) ∈ cyclic W u := by
    clear hx
    induction s with
    | zero => exact basis_cyclic W u b
    | succ k ih => rw [pow_succ']; exact cyclic_prod W u hn N _ _ ih
  have eq1 : (A^s) (plane S W u a d) = (W^d) ((A^s) ((S^a) u)) := by
    rw [plane_swap S W u h]
    exact DFunLike.congr_fun ((prod_commute_right S W hn N h.commute (i-1)).pow_pow s d).eq _
  have eq2 : (B^s) (plane W S u b c) = (S^c) ((B^s) ((W^b) u)) := by
    rw [plane_swap W S u (swap_axes S W u h)]
    exact DFunLike.congr_fun ((prod_commute_right W S hn N h.commute.symm (j-1)).pow_pow s c).eq _
  rw [eq1,eq2,coordinate S W u h.commute h.wv h.right h.unit d c _ _ hx hy,
    power_eval A s, power_eval B s]
  unfold A B
  ring

end Bidisc
namespace Bidisc
open Finset
open scoped Classical
abbrev Colour := Fin 2 × Fin 2
noncomputable def indexOfBand (N a : ℕ) :=
  if h : ∃ i, a ∈ band N i then Classical.choose h else 0
noncomputable def colour (N a b : ℕ) : Colour :=
  (⟨indexOfBand N a % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨indexOfBand N b % 2, Nat.mod_lt _ (by decide)⟩)
noncomputable def mask (N : ℕ) (p : Colour) (f : ℕ → ℕ → ℂ) (a b : ℕ) :=
  if colour N a b = p then f a b else 0

theorem band_index {N a i : ℕ} (hN : 0 < N) (ha : a ∈ band N i) : indexOfBand N a = i := by
  have H : ∃ j, a ∈ band N j := ⟨i,ha⟩
  rw [indexOfBand,dif_pos H]
  have h := mem_Ico.mp (Classical.choose_spec H)
  have g := mem_Ico.mp ha
  rcases lt_trichotomy (Classical.choose H) i with hi|hi|hi
  · exact False.elim ((not_lt_of_ge ((cut_mono hN hi).trans g.1)) h.2)
  · exact hi
  · exact False.elim ((not_lt_of_ge ((cut_mono hN hi).trans h.1)) g.2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
    {N : ℕ}
theorem tile_zero (hN : 0 < N) (p : Colour) (f : ℕ → ℕ → ℂ) (i j : ℕ)
    (bad : i % 2 ≠ p.1.val ∨ j % 2 ≠ p.2.val) :
    tile S W u N (mask N p f) i j = 0 := by
  unfold tile poly
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  have ne : colour N a b ≠ p := by
    intro e
    have e₁ := congrArg (fun q : Colour => q.1.val) e
    have e₂ := congrArg (fun q : Colour => q.2.val) e
    simp only [colour,band_index hN ha,band_index hN hb] at e₁ e₂
    exact bad.elim (fun h => h e₁) (fun h => h e₂)
  simp [mask,ne]

theorem cut_pos (N : ℕ) {i : ℕ} (hi : 0 < i) : cutoff N i = N^i := by
  cases i with
  | zero => omega
  | succ i => rfl

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n)
theorem parity_moment (h : Axes S W u) (hN : 0 < N) (p : Colour) (f : ℕ → ℕ → ℂ)
    (i j s : ℕ) :
    let X := tile S W u N (mask N p f)
    2 * ‖moment S W hn N i j s (stripY X i j) (stripX X i j)‖ ≤
    if 2 ≤ i ∧ 2 ≤ j then 2 * ‖pairing S W u hn N s (mask N p f) (i+1) (j+1)‖ else 0 := by
  intro X
  have Z := tile_zero S W u hN p f
  by_cases hi : i % 2 = p.1.val
  case neg =>
    have e : stripX X i j = 0 := sum_eq_zero fun b _ => Z i b (Or.inl hi)
    simp only [e,moment,map_zero,inner_zero_right,norm_zero,mul_zero]
    split <;> positivity
  by_cases hj : j % 2 = p.2.val
  case neg =>
    have e : stripY X i j = 0 := sum_eq_zero fun a _ => Z a j (Or.inr hj)
    simp only [e,moment,map_zero,inner_zero_left,norm_zero,mul_zero]
    split <;> positivity
  have ex : stripX X i j = stripX X i (j-1) := by
    cases j with
    | zero => rfl
    | succ k =>
      rw [stripX,sum_range_succ,show X i k = 0 from Z i k (Or.inr (by omega)),add_zero]
      rfl
  have ey : stripY X i j = stripY X (i-1) j := by
    cases i with
    | zero => rfl
    | succ k =>
      rw [stripY,sum_range_succ,show X k j = 0 from Z k j (Or.inl (by omega)),add_zero]
      rfl
  rw [ex,ey]
  split
  next good =>
    have e := mixed_identity S W u hn N h (mask N p f) (i+1) (j+1) s
    simp only [Nat.add_sub_cancel,show i+1-2=i-1 by omega,show j+1-2=j-1 by omega] at e
    unfold X
    rw [stripY_eq S W u N hN,stripX_eq S W u N hN,cut_pos N (i := i-1) (by omega),
      cut_pos N (i := j-1) (by omega), ← e]
    simp only [band,cut_pos N (i := i) (by omega),cut_pos N (i := j) (by omega),
      cut_pos N (i := i+1) (by omega),cut_pos N (i := j+1) (by omega),block,Nat.add_sub_cancel,le_refl]
  next bad =>
    rcases show i-1 = 0 ∨ j-1 = 0 by omega with hi'|hj'
    · simp [hi',stripY,moment]
    · simp [hj',stripX,moment]
end Bidisc
namespace Bidisc
open Finset Filter

theorem shift_rows (n : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ rows n, g i) = ∑ i ∈ range n, if 2 ≤ i then g (i+1) else 0 := by
  rw [← sum_filter]
  refine sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_filter,mem_range,rows,mem_Ico]; intros
  all_goals first | omega | congr 1; omega

theorem sum_rows (n : ℕ) (G : ℕ → ℕ → ℕ → ℝ) :
    (∑ t ∈ range (n-1), ∑ i ∈ rows n, ∑ j ∈ rows n, G i j t) =
    ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range (n-1),
      if 2 ≤ i ∧ 2 ≤ j then G (i+1) (j+1) t else 0 := by
  rw [sum_comm,shift_rows]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  by_cases hi : 2 ≤ i
  · simp only [hi,if_true,true_and]
    apply sum_congr rfl
    intro t _
    rw [shift_rows]
  · simp [hi]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
    [CompleteSpace E] {n : ℕ} (hn : 0 < n)

theorem one_colour (h : Axes S W u) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : Colour) (f : ℕ → ℕ → ℂ),
    gridSquare S W hn N (tile S W u N (mask N p f)) ≤ 690 * mass (N^n) (mask N p f) := by
  filter_upwards [opposite_bound S W u hn h.unit h.wu h.wv, eventually_gt_atTop 0] with N H hN
  intro p f
  let g := mask N p f
  apply (tiled_grid S W u hn N h hN g).trans
  refine le_trans (b := 162 * mass (N^n) g + opposite S W u hn N g) (add_le_add_left ?_ _) ?_
  · unfold opposite
    rw [sum_rows n (fun i j t => coeff n (t+1) i j * (2 * ‖pairing S W u hn N (t+1) g i j‖))]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro t _
    have hc : 0 ≤ coeff n (t+1) (i+1) (j+1) := by
      unfold coeff
      split
      · dsimp; positivity
      · exact le_rfl
    have B := mul_le_mul_of_nonneg_left (parity_moment S W u hn h hN p f i j (t+1)) hc
    rw [mul_ite,mul_zero] at B
    exact B
  · change _ ≤ 690 * mass (N^n) g
    linarith only [H g]

end Bidisc
namespace Bidisc
open Finset Filter

theorem mask_mass (N m : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ p : Colour, mass m (mask N p f) = mass m f := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (colour N a b)]
  · simp [mask]
  · intro p _ hp
    simp [mask,Ne.symm hp]
  · simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
theorem mask_poly (N : ℕ) (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ p : Colour, poly S W u I J (mask N p f) = poly S W u I J f := by
  unfold poly
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (colour N a b)]
  · simp [mask]
  · intro p _ hp
    simp [mask,Ne.symm hp]
  · simp

omit [InnerProductSpace ℂ E] in
theorem four_terms (v : Colour → E) :
    ‖∑ p, v p‖^2 ≤ 4 * ∑ p, ‖v p‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have H := sum_mul_sq_le_sq_mul_sq univ (fun _ : Colour => (1:ℝ)) (fun p => ‖v p‖)
  simpa [Colour,show (2:ℝ)*2 = 4 by norm_num] using H

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n)
theorem projected_square (h : Axes S W u) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℕ → ℂ,
    (∑ a ∈ range n, ‖rectangle S W hn N a (n-1-a)
      (poly S W u (range (N^(a+1))) (range (N^(n-a))) f)‖^2) ≤ 2760 * mass (N^n) f := by
  filter_upwards [one_colour S W u hn h,eventually_gt_atTop 0] with N H hN
  intro f
  calc
    _ ≤ 4 * ∑ p : Colour, gridSquare S W hn N (tile S W u N (mask N p f)) := by
      unfold gridSquare
      rw [sum_comm (s := (univ : Finset Colour)),mul_sum]
      apply sum_le_sum
      intro a ha
      have ha' := mem_range.mp ha
      simp only [box_eq S W u N hN,cut_pos N (i := n-a) (by omega),
        cut_pos N (i := a+1) (by omega)]
      conv_lhs => rw [← mask_poly S W u N _ _ f,map_sum]
      exact four_terms _
    _ ≤ 4 * ∑ p : Colour, 690 * mass (N^n) (mask N p f) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => H p f) (by norm_num)
    _ = _ := by rw [← mul_sum,mask_mass,← mul_assoc]; norm_num
end Bidisc
namespace Bidisc
open Finset
noncomputable def decay (N i u : ℕ) := Real.exp (-((u:ℝ)/(N:ℝ)^i))
noncomputable def cutMultiplier (N i u : ℕ) : ℝ := if u < N^i then 1 else 0

theorem decay_unit (N i u : ℕ) : decay N i u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
theorem step_unit (N i u : ℕ) : cutMultiplier N i u ∈ Set.Icc (0:ℝ) 1 := by
  unfold cutMultiplier
  split <;> simp

theorem error_step {N : ℕ} (hN : 0 < N) (u i : ℕ) :
    |decay N (i+1) u - cutMultiplier N (i+1) u| ≤
      (N:ℝ)⁻¹ + (cutMultiplier N (i+2) u - cutMultiplier N i u) := by
  have H := decay_unit N (i+1) u
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hi : N^i ≤ N^(i+1) := Nat.pow_le_pow_right hN (by omega)
  have hj : N^(i+1) ≤ N^(i+2) := Nat.pow_le_pow_right hN (by omega)
  by_cases hu : u < N^i
  · rw [cutMultiplier,if_pos (hu.trans_le hi),cutMultiplier,if_pos (hu.trans_le (hi.trans hj)),cutMultiplier,
        if_pos hu,sub_self,add_zero,abs_of_nonpos (sub_nonpos.mpr H.2)]
    have hu' : (u:ℝ) ≤ (N:ℝ)^i := by exact_mod_cast hu.le
    have hr : (u:ℝ)/(N:ℝ)^(i+1) ≤ (N:ℝ)⁻¹ := by
      rw [div_le_iff₀ (by positivity),pow_succ,mul_comm ((N:ℝ)^i),← mul_assoc,
        inv_mul_cancel₀ hn.ne',one_mul]
      exact hu'
    unfold decay
    linarith only [hr,Real.add_one_le_exp (-((u:ℝ)/(N:ℝ)^(i+1)))]
  by_cases hv : u < N^(i+2)
  · rw [show cutMultiplier N (i+2) u = 1 from if_pos hv,show cutMultiplier N i u = 0 from if_neg hu]
    have J := step_unit N (i+1) u
    exact abs_le.mpr ⟨by linarith [H.1,J.2,inv_nonneg.mpr hn.le],
      by linarith [H.2,J.1,inv_nonneg.mpr hn.le]⟩
  · rw [cutMultiplier,if_neg (by omega),cutMultiplier,if_neg hv,cutMultiplier,if_neg hu,sub_zero,sub_zero,
        add_zero,abs_of_nonneg H.1,decay,Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) hn).mpr
    have hu' : (N:ℝ)^(i+2) ≤ (u:ℝ) := by exact_mod_cast le_of_not_gt hv
    have hr : (N:ℝ) ≤ (u:ℝ)/(N:ℝ)^(i+1) := by
      rw [le_div_iff₀ (by positivity),mul_comm,← pow_succ]
      exact hu'
    linarith only [hr,Real.add_one_le_exp ((u:ℝ)/(N:ℝ)^(i+1))]

theorem error_sum {n N : ℕ} (hN : 0 < N) (hl : n ≤ N) (u : ℕ) :
    ∑ i ∈ range n, |decay N (i+1) u - cutMultiplier N (i+1) u| ≤ 3 := by
  apply (sum_le_sum (s := range n) fun i _ => error_step hN u i).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← div_eq_mul_inv]
  let g (i : ℕ) := cutMultiplier N i u + cutMultiplier N (i+1) u
  have eq (i : ℕ) : cutMultiplier N (i+2) u - cutMultiplier N i u = g (i+1) - g i := by unfold g; ring
  simp_rw [eq]
  rw [sum_range_sub]
  unfold g
  have H : (n:ℝ)/N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)
  linarith only [H,(step_unit N n u).2,(step_unit N (n+1) u).2,
    (step_unit N 0 u).1,(step_unit N 1 u).1]
theorem product_error {a b c d : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    |a*b-c*d|^2 ≤ |a-c| + |b-d| := by
  have H : |a*b-c*d| ≤ 1 := abs_le.mpr
    ⟨by linarith [mul_nonneg ha.1 hb.1,mul_le_one₀ hc.2 hd.1 hd.2],
      by linarith [mul_nonneg hc.1 hd.1,mul_le_one₀ ha.2 hb.1 hb.2]⟩
  apply (show |a*b-c*d|^2 ≤ |a*b-c*d| by nlinarith [abs_nonneg (a*b-c*d)]).trans
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
    (mul_le_of_le_one_left (abs_nonneg _) hc.2)

theorem error_pair {n N : ℕ} (hN : 0 < N) (hl : n ≤ N) (u v : ℕ) :
    ∑ i ∈ range n, |decay N (i+1) u * decay N (n-i) v -
      cutMultiplier N (i+1) u * cutMultiplier N (n-i) v|^2 ≤ 6 := by
  apply (sum_le_sum (s := range n) fun i _ => product_error (decay_unit N (i+1) u)
    (decay_unit N (n-i) v) (step_unit N (i+1) u) (step_unit N (n-i) v)).trans
  rw [sum_add_distrib]
  have H := error_sum hN hl v
  rw [← sum_range_reflect] at H
  have E : ∑ i ∈ range n, |decay N (n-i) v - cutMultiplier N (n-i) v| ≤ 3 := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) H
    intro i hi
    have := mem_range.mp hi
    rw [show n-i = n-1-i+1 by omega]
  linarith only [E,error_sum hN hl u]
end Bidisc
namespace Bidisc
open Finset Filter

noncomputable def dilate (N i j : ℕ) (f : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  ((decay N i a * decay N j b : ℝ) : ℂ) * f a b
noncomputable def truncate (N i j : ℕ) (f : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  ((cutMultiplier N i a * cutMultiplier N j b : ℝ) : ℂ) * f a b

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
theorem kernel_le (A B : Iso E) {n : ℕ} (hn : 0 < n) (x : E) :
    ‖kernel A B n x‖ ≤ ‖x‖ := by
  rw [kernel,LinearMap.smul_apply,LinearMap.sum_apply,norm_smul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  change (n:ℝ)⁻¹ * ∑ k ∈ range n, ‖atom A B n k x‖ ≤ ‖x‖
  simp only [LinearIsometry.norm_map,sum_const,card_range,nsmul_eq_mul,← mul_assoc]
  rw [inv_mul_cancel₀ (by positivity),one_mul]

theorem trunc_poly {N i j m : ℕ} (hi : N^i ≤ m) (hj : N^j ≤ m) (f : ℕ → ℕ → ℂ) :
    poly S W u (range m) (range m) (truncate N i j f) =
    poly S W u (range (N^i)) (range (N^j)) f := by
  unfold poly
  rw [← sum_subset (range_mono hi) (f := fun a => ∑ b ∈ range m, truncate N i j f a b • plane S W u a b)
    (by intro a _ ha; simp [truncate,cutMultiplier,mt mem_range.mpr ha])]
  apply sum_congr rfl
  intro a ha
  rw [← sum_subset (range_mono hj) (f := fun b => truncate N i j f a b • plane S W u a b)
    (by intro b _ hb; simp [truncate,cutMultiplier,mt mem_range.mpr hb])]
  apply sum_congr rfl
  intro b hb
  simp [truncate,cutMultiplier,mem_range.mp ha,mem_range.mp hb]

theorem poly_error (h : Axes S W u) {n N : ℕ} (hN : 0 < N) (hl : n ≤ N)
    (m : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ i ∈ range n, ‖poly S W u (range m) (range m) (dilate N (i+1) (n-i) f) -
      poly S W u (range m) (range m) (truncate N (i+1) (n-i) f)‖^2) ≤ 6 * mass m f := by
  have sub (g k : ℕ → ℕ → ℂ) :
      poly S W u (range m) (range m) g - poly S W u (range m) (range m) k =
      poly S W u (range m) (range m) (fun a b => g a b - k a b) := by
    simp only [poly,sub_smul,sum_sub_distrib]
  simp only [sub,poly_norm S W u h]
  rw [sum_comm]
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro b _
  simp only [dilate,truncate,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,← sum_mul]
  exact mul_le_mul_of_nonneg_right (error_pair hN hl a b) (sq_nonneg _)

theorem triangle_square (A B : Iso E) {n : ℕ} (hn : 0 < n) (x y : E) :
    ‖kernel A B n x‖^2 ≤ 2*‖kernel A B n y‖^2 + 2*‖x-y‖^2 := by
  have H := norm_sub_le (kernel A B n y) (kernel A B n (y-x))
  rw [map_sub,sub_sub_cancel] at H
  have H' := kernel_le A B hn (y-x)
  rw [norm_sub_rev,map_sub] at H'
  have h : ‖kernel A B n x‖ ≤ ‖kernel A B n y‖ + ‖x-y‖ := H.trans (by gcongr)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖kernel A B n y‖-‖x-y‖)]

theorem mass_mono {l m : ℕ} (hl : l ≤ m) (f : ℕ → ℕ → ℂ) : mass l f ≤ mass m f := by
  unfold mass
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hl) (by intros; positivity)) ?_
  apply sum_le_sum
  intro i _
  exact sum_le_sum_of_subset_of_nonneg (range_mono hl) (by intros; positivity)

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n)
/-- The polynomial square estimate with the radii of the manuscript.
The square of side m can be any square containing the projection ranges. -/
theorem dilated_square (h : Axes S W u) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, N^n ≤ m → ∀ f : ℕ → ℕ → ℂ,
    (∑ a ∈ range n, ‖rectangle S W hn N a (n-1-a)
      (poly S W u (range m) (range m) (dilate N (a+1) (n-a) f))‖^2) ≤ 5532 * mass m f := by
  filter_upwards [projected_square S W u hn h,eventually_ge_atTop n] with N H hl
  intro m hm f
  have hN := hn.trans_le hl
  let x (i : ℕ) := poly S W u (range m) (range m) (dilate N (i+1) (n-i) f)
  let y (i : ℕ) := poly S W u (range m) (range m) (truncate N (i+1) (n-i) f)
  have he : ∑ i ∈ range n, ‖x i - y i‖^2 ≤ 6 * mass m f := poly_error S W u h hN hl m f
  have hp : ∑ i ∈ range n, ‖rectangle S W hn N i (n-1-i) (y i)‖^2 ≤ 2760 * mass m f := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) ((H f).trans
      (mul_le_mul_of_nonneg_left (mass_mono hm f) (by norm_num)))
    intro i hi
    have := mem_range.mp hi
    unfold y
    rw [trunc_poly S W u ((Nat.pow_le_pow_right hN (show i+1 ≤ n by omega)).trans hm)
      ((Nat.pow_le_pow_right hN (show n-i ≤ n by omega)).trans hm)]
  have HH (i : ℕ) : ‖rectangle S W hn N i (n-1-i) (x i)‖^2 ≤
      2 * ‖rectangle S W hn N i (n-1-i) (y i)‖^2 + 2 * ‖x i-y i‖^2 :=
    triangle_square _ _ hn _ _
  apply (sum_le_sum (s := range n) fun i _ => HH i).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hp,he]
end Bidisc
noncomputable section
namespace Bidisc.Angles
open MeasureTheory UnitAddTorus AddCircle Filter Topology Finset
attribute [local instance] Real.fact_zero_lt_one
scoped instance circleSpace : MeasureSpace UnitAddCircle := ⟨haarAddCircle⟩
scoped instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure haarAddCircle)
scoped instance circleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure haarAddCircle)

abbrev Pair := UnitAddTorus Bool
abbrev ArrayT (n : ℕ) := UnitAddTorus (Bool × Fin n)
def powers (n N : ℕ) (x : Pair) : ArrayT n := fun i => (N^i.2.val) • x i.1

@[fun_prop] theorem powers_cont (n N : ℕ) : Continuous (powers n N) := by
  unfold powers
  fun_prop

theorem digits {n N : ℕ} (a : Fin n → ℤ) (hN : 0 < N)
    (bound : ∀ i, (a i).natAbs < N)
    (zero : ∑ i, a i * (N:ℤ)^i.val = 0) : ∀ i, a i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ] at zero
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,← mul_assoc,← sum_mul] at zero
    have d : (N:ℤ) ∣ a 0 := by
      exact ⟨-(∑ i : Fin n, a i.succ * (N:ℤ)^i.val), by linear_combination zero⟩
    have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by simpa using bound 0)
    rw [e,zero_add] at zero
    have H := ih (fun i => a i.succ) (fun i => bound i.succ)
      ((mul_eq_zero.mp zero).resolve_right (by positivity))
    exact Fin.cases e H

theorem mean_char {d : Type} [Fintype d] (a : d → ℤ) :
    (∫ x, mFourier a x) = if a = 0 then 1 else 0 := by
  classical
  have H := orthonormal_iff_ite.mp (orthonormal_mFourier (d := d)) 0 a
  simpa only [mFourierLp,ContinuousMap.inner_toLp,mFourier_zero,ContinuousMap.one_apply,
    map_one,mul_one,eq_comm (a := (0 : d → ℤ))] using H

def collapse {n : ℕ} (N : ℕ) (a : Bool × Fin n → ℤ) (b : Bool) :=
  ∑ i : Fin n, a (b,i) * (N:ℤ)^i.val

theorem pull_char {n : ℕ} (N : ℕ) (a : Bool × Fin n → ℤ) (x : Pair) :
    mFourier a (powers n N x) = mFourier (collapse N a) x := by
  simp only [mFourier, ContinuousMap.coe_mk,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro b _
  have aux (I : Finset (Fin n)) :
      ∏ i ∈ I, fourier (a (b,i)) (powers n N x (b,i)) =
        fourier (∑ i ∈ I, a (b,i)*(N:ℤ)^i.val) (x b) := by
    induction I using Finset.induction_on with
    | empty => simp [fourier_zero]
    | @insert i I hi ih =>
      rw [prod_insert hi,sum_insert hi,fourier_add,ih]
      congr 1
      rw [fourier_apply,fourier_apply,powers,← natCast_zsmul,Int.natCast_pow,mul_smul]
  exact aux univ

theorem int_cont {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem eventual_char {n : ℕ} (a : Bool × Fin n → ℤ) :
    ∀ᶠ N : ℕ in atTop, (∫ x, mFourier a (powers n N x)) = ∫ y, mFourier a y := by
  classical
  filter_upwards [eventually_gt_atTop (∑ i, (a i).natAbs)] with N hN
  have H : collapse N a = 0 ↔ a = 0 := by
    constructor
    · intro he
      funext ⟨b,i⟩
      exact digits (fun j => a (b,j)) (by omega : 0 < N)
        (fun j => lt_of_le_of_lt (single_le_sum (f := fun t => (a t).natAbs)
          (fun t _ => Nat.zero_le _) (mem_univ (b,j))) hN) (congrFun he b) i
    · rintro rfl
      funext b
      simp [collapse]
  simp only [pull_char,mean_char,H]

theorem eventual_poly {n : ℕ} (f : C(ArrayT n,ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    ∀ᶠ N : ℕ in atTop, (∫ x, f (powers n N x)) = ∫ y, f y := by
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨a,rfl⟩ := h; exact eventual_char a
  | zero => simp
  | add a b _ _ ha hb =>
    filter_upwards [ha,hb] with N h₁ h₂
    simp only [ContinuousMap.add_apply]
    erw [integral_add (int_cont (a.continuous.comp (powers_cont n N)))
      (int_cont (b.continuous.comp (powers_cont n N))),integral_add (int_cont a.continuous)
      (int_cont b.continuous),h₁,h₂]
  | smul c a _ ha =>
    filter_upwards [ha] with N h
    simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,h]

theorem haar_limit {n : ℕ} (f : ArrayT n → ℂ) (hf : Continuous f) :
    Tendsto (fun N => ∫ x, f (powers n N x)) atTop (𝓝 (∫ y, f y)) := by
  let F : C(ArrayT n, ℂ) := ⟨f,hf⟩
  have H : F ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := Bool × Fin n)))) : Set C(ArrayT n,ℂ)) := by
    change F ∈ (Submodule.span ℂ (Set.range (mFourier (d := Bool × Fin n)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨g,hg,h⟩ := Metric.mem_closure_iff.mp H (ε/2) (by positivity)
  rw [dist_eq_norm] at h
  filter_upwards [eventual_poly g hg] with N e
  have H₁ : ‖∫ x, f (powers n N x) - g (powers n N x)‖ ≤ ‖F-g‖ := by
    simpa only [measureReal_univ_eq_one,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := volume) (f := fun x => f (powers n N x) - g (powers n N x))
        (ae_of_all _ (fun x => (F-g).norm_coe_le_norm (powers n N x))))
  have H₂ : ‖∫ y, f y - g y‖ ≤ ‖F-g‖ := by
    simpa only [measureReal_univ_eq_one,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := volume) (f := fun y => f y - g y)
        (ae_of_all _ (fun y => (F-g).norm_coe_le_norm y)))
  erw [integral_sub (int_cont (hf.comp (powers_cont n N)))
    (int_cont (g.continuous.comp (powers_cont n N))),e,← dist_eq_norm] at H₁
  erw [integral_sub (int_cont hf) (int_cont g.continuous),← dist_eq_norm,dist_comm] at H₂
  exact lt_of_le_of_lt (dist_triangle _ (∫ y, g y) _) (lt_of_le_of_lt (add_le_add H₁ H₂) (by linarith))

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def phase (x : UnitAddCircle) : ℂ := x.toCircle
@[fun_prop] theorem phase_cont : Continuous phase :=
  continuous_subtype_val.comp continuous_toCircle
@[simp] theorem phase_norm (x : UnitAddCircle) : ‖phase x‖ = 1 := Circle.norm_coe _
theorem phase_add (x y : UnitAddCircle) : phase (x+y) = phase x * phase y := by
  simp [phase,toCircle_add]
@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
theorem phase_real (t : ℝ) : phase t = circleMap 0 1 (2 * Real.pi * t) := by
  simp [phase,toCircle_apply_mk,circleMap_zero,Circle.coe_exp]
theorem phase_onto (z : ℂ) (hz : ‖z‖ = 1) : ∃ t, phase t = z := by
  refine ⟨((z.arg/(2*Real.pi) : ℝ) : UnitAddCircle),?_⟩
  rw [phase_real,mul_div_cancel₀ _ (by positivity),circleMap_zero,Complex.ofReal_one,one_mul]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

theorem mean_value (f : ℂ → ℂ) (h : DifferentiableOn ℂ f (Metric.closedBall 0 1)) :
    (∫ t, f (phase t)) = f 0 := by
  have H := h.circleIntegral_sub_inv_smul (w := 0) (by simp)
  have aux (θ : ℝ) : deriv (circleMap 0 1) θ •
      ((circleMap 0 1 θ - 0)⁻¹ • f (circleMap 0 1 θ)) =
      Complex.I * f (circleMap 0 1 θ) := by
    have ne : circleMap 0 1 θ ≠ 0 := by simp [circleMap_zero,Complex.exp_ne_zero]
    rw [deriv_circleMap,sub_zero,smul_eq_mul,smul_eq_mul,mul_comm _ Complex.I,mul_assoc]
    field_simp
  unfold circleIntegral at H
  simp_rw [aux] at H
  rw [intervalIntegral.integral_const_mul,smul_eq_mul,mul_comm _ Complex.I,mul_assoc] at H
  have H' := mul_left_cancel₀ Complex.I_ne_zero H
  have J := fourierCoeff_eq_intervalIntegral (fun x => f (phase x)) 0 0
  simp only [fourierCoeff,neg_zero,fourier_zero,one_smul,div_one,zero_add,phase_real] at J
  rw [intervalIntegral.integral_comp_mul_left (fun t => f (circleMap 0 1 t))
      (Real.two_pi_pos.ne'),mul_zero,mul_one,H'] at J
  change (∫ t, f (phase t) ∂haarAddCircle) = f 0
  rw [J,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,
    ← mul_assoc,inv_mul_cancel₀ (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')),one_mul]

theorem haar_real {n : ℕ} (f : ArrayT n → ℝ) (hf : Continuous f) :
    Tendsto (fun N => ∫ x, f (powers n N x)) atTop (𝓝 (∫ y, f y)) := by
  have H := haar_limit (fun x => (f x : ℂ)) (Complex.continuous_ofReal.comp hf)
  simp only [integral_complex_ofReal] at H
  exact Complex.continuous_re.continuousAt.tendsto.comp H

theorem scalar_mean (f : ℂ → ℂ) (h : DifferentiableOn ℂ f (Metric.closedBall 0 1)) :
    (∫ t, (f (phase t)).re) = (f 0).re := by
  have hf : Continuous (fun t => f (phase t)) := h.continuousOn.comp_continuous
    phase_cont (by intro t; simp [Metric.mem_closedBall])
  have H := integral_re (int_cont (μ := volume) hf)
  rw [mean_value f h] at H
  exact H

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def mob (r : ℝ) (z : ℂ) := (r+z)/(1+r*z)
theorem den_ne {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1+(r:ℂ)*z ≠ 0 := by
  intro h
  have E := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_one,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at E
  linarith [mul_le_of_le_one_right hr hz]

theorem mob_defect (r : ℝ) (z : ℂ) :
    ‖1+(r:ℂ)*z‖^2 - ‖(r:ℂ)+z‖^2 = (1-r^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_add,Complex.normSq_mul,Complex.normSq_one,
    Complex.normSq_ofReal,one_mul,map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re]
  ring

theorem mob_le {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖mob r z‖ ≤ 1 := by
  rw [mob,norm_div,div_le_one (norm_pos_iff.mpr (den_ne hr hr' hz))]
  have h := mul_nonneg (show 0 ≤ 1-r^2 by nlinarith)
    (show 0 ≤ 1-‖z‖^2 by nlinarith [norm_nonneg z])
  nlinarith [mob_defect r z,norm_nonneg (1+(r:ℂ)*z)]

theorem mob_norm {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖mob r z‖ = 1 := by
  rw [mob,norm_div,div_eq_iff (norm_ne_zero_iff.mpr (den_ne hr hr' hz.le)),one_mul]
  have h := mob_defect r z
  rw [hz] at h
  nlinarith [norm_nonneg ((r:ℂ)+z),norm_nonneg (1+(r:ℂ)*z)]

def potential (q : ℝ) (z : ℂ) := Real.log 2 - Real.log ‖1-(q:ℂ)*z‖

theorem scaled_lt {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(q:ℂ)*z‖ < 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
  exact (mul_le_of_le_one_right hq hz).trans_lt hq'

theorem one_sub_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ‖1-z‖ := by
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; simp at hz))

theorem pot_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ potential q z := by
  have H := scaled_lt hq hq' hz
  exact sub_nonneg.mpr (Real.log_le_log (one_sub_pos H)
    ((norm_sub_le _ _).trans (by rw [norm_one]; linarith)))

theorem pot_cont {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hf : Continuous f) (hn : ∀ x, ‖f x‖ ≤ 1) :
    Continuous (fun x => potential q (f x)) :=
  continuous_const.sub ((continuous_const.sub (continuous_const.mul hf)).norm.log
    fun x => (one_sub_pos (scaled_lt hq hq' (hn x))).ne')

theorem pot_step {z : ℂ} (hz : ‖z‖ ≤ 1) {r q : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hq : 0 ≤ q) (hq' : q < 1) :
    potential q ((r:ℂ)^2*z) ≤ potential q z - Real.log r := by
  let v := (q:ℂ)*z
  have hv : ‖v‖ < 1 := scaled_lt hq hq' hz
  have D := mob_defect r (-((r:ℂ)*v))
  rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.le,
    show (r:ℂ) + -(↑r*v) = r*(1-v) by ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hr.le, show 1+(r:ℂ)* -(↑r*v)=1-(r:ℂ)^2*v by ring] at D
  have hn := mul_nonneg (show 0 ≤ 1-r^2 by nlinarith)
    (show 0 ≤ 1-(r*‖v‖)^2 by
      have := mul_le_of_le_one_right hr.le hv.le
      nlinarith [mul_nonneg hr.le (norm_nonneg v)])
  have h : r * ‖1-v‖ ≤ ‖1-(r:ℂ)^2*v‖ := by nlinarith [norm_nonneg (1-(r:ℂ)^2*v)]
  have l := Real.log_le_log (mul_pos hr (one_sub_pos hv)) h
  rw [Real.log_mul hr.ne' (one_sub_pos hv).ne'] at l
  unfold potential
  rw [mul_left_comm (q:ℂ)]
  unfold v at l
  linarith

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

abbrev disc := Metric.closedBall (0:ℂ) 1
theorem disc_norm {z : ℂ} (hz : z ∈ disc) : ‖z‖ ≤ 1 := by
  simpa [disc,Metric.mem_closedBall] using hz

theorem pot_mean {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f disc) (hb : ∀ z ∈ disc, ‖f z‖ ≤ 1) :
    (∫ t, potential q (f (phase t))) = potential q (f 0) := by
  have H : DifferentiableOn ℂ (fun z => Complex.log (1-(q:ℂ)*f z)) disc := by
    apply (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul hf)).clog
    intro z hz
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (scaled_lt hq hq' (hb z hz)))
  have h := scalar_mean _ H
  have C : Continuous (fun t => Complex.log (1-(q:ℂ)*f (phase t))) :=
    H.continuousOn.comp_continuous phase_cont (by intro t; simp [disc,Metric.mem_closedBall])
  have hi := int_cont (μ := volume) (Complex.continuous_re.comp C)
  simp only [Function.comp_def,Complex.log_re] at h hi
  unfold potential
  rw [integral_sub (integrable_const _) hi,h,integral_const,measureReal_univ_eq_one,one_smul]

theorem mob_deriv {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {a : ℂ} (ha : ‖a‖ = 1) :
    DifferentiableOn ℂ (fun z => mob r (z*a)) disc := by
  apply DifferentiableOn.div
  · fun_prop
  · fun_prop
  · intro z hz
    exact den_ne hr hr' (by rw [norm_mul,ha,mul_one]; exact disc_norm hz)

theorem poisson_pair {q r : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hr : 0 ≤ r) (hr' : r < 1)
    {z a b : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (∫ t, potential q (z * (mob r (phase t * a) * mob r (phase t * b)))) =
      potential q ((r:ℂ)^2 * z) := by
  have h := pot_mean hq hq' (fun w => z * (mob r (w*a) * mob r (w*b)))
    ((differentiableOn_const _).mul ((mob_deriv hr hr' ha).mul (mob_deriv hr hr' hb)))
    (by
      intro w hw
      rw [norm_mul,hz,one_mul,norm_mul]
      exact mul_le_one₀ (mob_le hr hr' (by rw [norm_mul,ha,mul_one]; exact disc_norm hw))
        (norm_nonneg _) (mob_le hr hr' (by rw [norm_mul,hb,mul_one]; exact disc_norm hw)))
  rw [h]
  simp only [zero_mul,show mob r 0 = (r:ℂ) by simp [mob],sq,mul_comm z]

theorem initial_mean {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∫ t, potential q (phase t)) = Real.log 2 := by
  have h := pot_mean hq hq' id differentiableOn_id (fun _ hz => disc_norm hz)
  simpa [potential] using h

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
abbrev Space (n : ℕ) := ArrayT (n+1)
def slot (n j : ℕ) : Fin (n+1) := ⟨min j n, by omega⟩
def coord (b : Bool) (j : ℕ) (x : Space n) : ℂ := phase (x (b,slot n j))
@[fun_prop] theorem coord_cont (b : Bool) (j : ℕ) :
    Continuous (coord (n := n) b j) := phase_cont.comp (continuous_apply _)
@[simp] theorem coord_norm (b : Bool) (j : ℕ) (x : Space n) : ‖coord b j x‖ = 1 :=
  phase_norm _

def turn (k : ℕ) (t : UnitAddCircle) : Space n :=
  fun i => if (i.1 = true ∧ i.2.val = k+1) ∨ (i.1 = false ∧ i.2.val = n-1-k) then t else 0
def base (t : UnitAddCircle) : Space n :=
  fun i => if i.1 = true ∧ i.2.val = 0 then t else 0

@[fun_prop] theorem turn_cont (k : ℕ) : Continuous (turn (n := n) k) := by
  apply continuous_pi
  intro i
  unfold turn
  split <;> fun_prop
@[fun_prop] theorem base_cont : Continuous (base (n := n)) := by
  apply continuous_pi
  intro i
  unfold base
  split <;> fun_prop

def inc (k : ℕ) (x : Space n) :=
  mob (radius n) (coord true (k+1) x) * mob (radius n) (coord false (n-1-k) x)
def walk (x : Space n) : ℕ → ℂ
  | 0 => coord true 0 x
  | k+1 => walk x k * inc k x

theorem walk_norm (hn : 0 < n) (x : Space n) (k : ℕ) : ‖walk x k‖ = 1 := by
  induction k with
  | zero => exact coord_norm _ _ _
  | succ k ih =>
    rw [walk,inc,norm_mul,ih,one_mul,norm_mul,
      mob_norm (radius_pos n).le (radius_lt hn) (coord_norm _ _ _),
      mob_norm (radius_pos n).le (radius_lt hn) (coord_norm _ _ _),one_mul]

theorem mob_cont {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hn : 0 < n)
    (hf : Continuous f) (h : ∀ x, ‖f x‖ = 1) : Continuous (fun x => mob (radius n) (f x)) :=
  (continuous_const.add hf).div (continuous_const.add (continuous_const.mul hf))
    fun x => den_ne (radius_pos n).le (radius_lt hn) (h x).le

theorem walk_cont (hn : 0 < n) (k : ℕ) : Continuous (fun x : Space n => walk x k) := by
  induction k with
  | zero => exact coord_cont _ _
  | succ k ih => exact ih.mul ((mob_cont hn (coord_cont true (k+1)) (coord_norm _ _)).mul
      (mob_cont hn (coord_cont false (n-1-k)) (coord_norm _ _)))

theorem past {k : ℕ} (hk : k < n) (x : Space n) (t : UnitAddCircle) {j : ℕ}
    (hj : j ≤ k) : walk (turn k t + x) j = walk x j := by
  induction j with
  | zero => simp [walk,coord,turn,slot]
  | succ j ih =>
    rw [walk,walk,ih (by omega)]
    have a : min (j+1) n ≠ k+1 := by omega
    have b : min (n-1-j) n ≠ n-1-k := by omega
    simp [inc,coord,turn,slot,a,b]

theorem next_turn {k : ℕ} (hk : k < n) (x : Space n) (t : UnitAddCircle) :
    walk (turn k t + x) (k+1) = walk x k *
      (mob (radius n) (phase t * coord true (k+1) x) *
       mob (radius n) (phase t * coord false (n-1-k) x)) := by
  rw [walk,past hk x t le_rfl]
  simp [inc,coord,turn,slot,show min (k+1) n = k+1 by omega,
    show min (n-1-k) n = n-1-k by omega,phase_add]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {n : ℕ}

theorem average_on (A : Set (Space n)) (hA : MeasurableSet A)
    (v : UnitAddCircle → Space n) (hv : Continuous v)
    (pres : ∀ t x, v t + x ∈ A ↔ x ∈ A)
    (f : Space n → ℝ) (hf : Continuous f) :
    (∫ x in A, f x) = ∫ x in A, ∫ t, f (v t + x) := by
  have H (t : UnitAddCircle) :
      (∫ x in A, f (v t + x)) = ∫ x in A, f x := by
    rw [← integral_indicator hA,← integral_indicator hA,
        ← integral_add_left_eq_self (A.indicator f) (v t)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((pres t x).mpr h)]
    · rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (mt (pres t x).mp h)]
  have C : Continuous (Function.uncurry (fun x : Space n => fun t => f (v t + x))) := by
    unfold Function.uncurry
    fun_prop
  rw [integral_integral_swap (int_cont C)]
  simp_rw [H]
  simp

theorem average_all (v : UnitAddCircle → Space n) (hv : Continuous v)
    (f : Space n → ℝ) (hf : Continuous f) :
    (∫ x, f x) = ∫ x, ∫ t, f (v t + x) := by
  simpa only [Measure.restrict_univ] using
    average_on Set.univ MeasurableSet.univ v hv (fun _ _ => by simp) f hf

def avoid (n : ℕ) (δ : ℝ) (k : ℕ) : Set (Space n) :=
  {x | ∀ j < k, δ ≤ ‖1-walk x j‖}

theorem avoid_meas (hn : 0 < n) (δ : ℝ) (k : ℕ) : MeasurableSet (avoid n δ k) := by
  simp only [avoid,Set.setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (continuous_const.sub (walk_cont hn j)).norm.measurable

theorem walk_pot_cont (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (k : ℕ) :
    Continuous (fun x : Space n => potential q (walk x k)) :=
  pot_cont hq hq' (walk_cont hn k) fun x => (walk_norm hn x k).le

theorem walk_mean (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∫ x : Space n, potential q (walk x 0)) = Real.log 2 := by
  rw [average_all base base_cont _ (walk_pot_cont hn hq hq' 0)]
  have H (x : Space n) : (∫ t, potential q (walk (base t + x) 0)) = Real.log 2 := by
    simp only [walk,coord,Pi.add_apply,base,slot,Nat.zero_min,and_self,if_true]
    exact (integral_add_right_eq_self (μ := volume) (fun t => potential q (phase t)) _).trans
      (initial_mean hq hq')
  simp_rw [H]
  simp

theorem walk_average {k : ℕ} (hk : k < n) (δ : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∫ x in avoid n δ (k+1), potential q (walk x (k+1))) =
      ∫ x in avoid n δ (k+1), potential q ((radius n:ℂ)^2 * walk x k) := by
  have hn : 0 < n := by omega
  have inv (t : UnitAddCircle) (x : Space n) :
      turn k t + x ∈ avoid n δ (k+1) ↔ x ∈ avoid n δ (k+1) := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [past hk x t (by omega : j ≤ k)]
  rw [average_on _ (avoid_meas hn _ _) (turn k) (turn_cont k) inv _ (walk_pot_cont hn hq hq' _)]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [next_turn hk]
  exact poisson_pair hq hq' (radius_pos n).le (radius_lt hn) (walk_norm hn _ _)
    (coord_norm _ _ _) (coord_norm _ _ _)

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {n : ℕ}

theorem walk_drift {k : ℕ} (hk : k < n) (δ : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∫ x in avoid n δ (k+1), potential q (walk x (k+1))) ≤
      (∫ x in avoid n δ (k+1), potential q (walk x k)) + 1/(n:ℝ) := by
  have hn : 0 < n := by omega
  rw [walk_average hk δ hq hq']
  have hc := walk_pot_cont hn hq hq' k
  have hd : Continuous (fun x : Space n => potential q ((radius n:ℂ)^2 * walk x k)) := by
    refine pot_cont hq hq' (continuous_const.mul (walk_cont hn k)) ?_
    intro x
    rw [norm_mul,walk_norm hn,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (radius_pos n)]
    exact pow_le_one₀ (radius_pos n).le (radius_lt hn).le
  have comp (x : Space n) : potential q ((radius n:ℂ)^2 * walk x k) ≤
      potential q (walk x k) + 1/(n:ℝ) := by
    have H := pot_step (walk_norm hn x k).le (radius_pos n) (radius_lt hn) hq hq'
    simpa only [radius,Real.log_exp,neg_div,sub_neg_eq_add] using H
  apply (integral_mono (int_cont hd) (int_cont (hc.add continuous_const)) comp).trans
  rw [integral_add (int_cont hc) (integrable_const _),setIntegral_const,smul_eq_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) measureReal_le_one)

theorem walk_bound (hn : 0 < n) {δ e : ℝ} (hd : 0 < δ) (hg : δ < e) (he : e < 1) :
    Real.log (2/e) * volume.real (avoid n δ n)ᶜ ≤ Real.log 2 + 1 := by
  let q := 1-(e-δ)
  have hq : 0 ≤ q := by unfold q; linarith
  have hq' : q < 1 := by unfold q; linarith
  have start : avoid n δ 0 = Set.univ := by ext; simp [avoid]
  have dec (k : ℕ) (_ : k < n) : avoid n δ (k+1) ⊆ avoid n δ k :=
    fun _ hx j hj => hx j (by omega)
  have high (k : ℕ) (_ : k < n) (x : Space n) (hx : x ∈ avoid n δ k \ avoid n δ (k+1)) :
      Real.log (2/e) ≤ potential q (walk x k) := by
    have ht : ‖1-walk x k‖ < δ := by
      by_contra! h
      apply hx.2
      intro j hj
      by_cases hj' : j = k
      · exact hj'.symm ▸ h
      exact hx.1 j (by omega)
    have H : ‖1-(q:ℂ)*walk x k‖ ≤ e := by
      rw [show 1-(q:ℂ)*walk x k = 1-walk x k+((1-q:ℝ):ℂ)*walk x k by push_cast; ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,walk_norm hn,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1-q)]
      unfold q
      linarith
    rw [Real.log_div (by norm_num) (hd.trans hg).ne']
    exact sub_le_sub_left (Real.log_le_log (one_sub_pos (scaled_lt hq hq' (walk_norm hn x k).le)) H) _
  have B := first_entry volume (avoid n δ) (fun k x => potential q (walk x k))
    (Real.log (2/e)) (1/(n:ℝ)) n start (avoid_meas hn δ) dec
    (fun k _ => int_cont (walk_pot_cont hn hq hq' k)) high (fun _ hk => walk_drift hk δ hq hq')
    (integral_nonneg (fun x => pot_nonneg hq hq' (walk_norm hn x n).le))
  rw [walk_mean hn hq hq',mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0)] at B
  exact B

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {n : ℕ}
def blade (x : Space n) (b : Bool) : ℕ → ℂ
  | 0 => coord b 0 x
  | k+1 => blade x b k * mob (radius n) (coord b (k+1) x)
def ratio (x : Space n) (k : ℕ) :=
  blade x true k * conj (blade x false (n-1-k))

theorem blade_cont (hn : 0 < n) (b : Bool) (k : ℕ) :
    Continuous (fun x : Space n => blade x b k) := by
  induction k with
  | zero => exact coord_cont _ _
  | succ k ih => exact ih.mul (mob_cont hn (coord_cont _ _) (coord_norm _ _))

theorem blade_norm (hn : 0 < n) (x : Space n) (b : Bool) (k : ℕ) : ‖blade x b k‖ = 1 := by
  induction k with
  | zero => exact coord_norm _ _ _
  | succ k ih =>
    rw [blade,norm_mul,ih,one_mul,mob_norm (radius_pos n).le (radius_lt hn) (coord_norm _ _ _)]

theorem ratio_cont (hn : 0 < n) (k : ℕ) : Continuous (fun x : Space n => ratio x k) :=
  (blade_cont hn _ _).mul (continuous_star.comp (blade_cont hn _ _))

theorem ratio_turn (hn : 0 < n) (x : Space n) {k : ℕ} (hk : k+1 < n) :
    ratio x (k+1) = ratio x k * inc k x := by
  let c := mob (radius n) (coord false (n-1-k) x)
  have hc : ‖c‖ = 1 := mob_norm (radius_pos n).le (radius_lt hn) (coord_norm _ _ _)
  have hc' : conj c * c = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  have hw : blade x false (n-1-k) = blade x false (n-1-(k+1)) * c := by
    rw [show n-1-k = n-1-(k+1)+1 by omega,blade]
    unfold c
    rw [show n-1-(k+1)+1 = n-1-k by omega]
  rw [ratio,ratio,hw,map_mul,blade]
  unfold inc
  change _ = _ * (_ * c)
  calc
    _ = blade x true k * mob (radius n) (coord true (k+1) x) *
        conj (blade x false (n-1-(k+1))) * (conj c * c) := by rw [hc',mul_one]
    _ = _ := by ac_rfl

theorem ratio_walk (hn : 0 < n) (x : Space n) {k : ℕ} (hk : k < n) :
    ratio x k = conj (blade x false (n-1)) * walk x k := by
  induction k with
  | zero => rw [ratio,Nat.sub_zero,blade,walk,mul_comm]
  | succ k ih => rw [ratio_turn hn x hk,ih (by omega),walk,mul_assoc]

theorem base_walk (hn : 0 < n) (x : Space n) (s : UnitAddCircle) (k : ℕ) :
    walk (base s + x) k = phase s * walk x k := by
  induction k with
  | zero => simp [walk,base,coord,slot,phase_add]
  | succ k ih =>
    have H : min (k+1) n ≠ 0 := by omega
    rw [walk,ih,walk,mul_assoc]
    simp [inc,base,coord,slot,H]

theorem shifted_walk (hn : 0 < n) (x : Space n) :
    ∃ a : UnitAddCircle, ∀ t k, k < n →
      ratio (base t + x) k = walk (base (a+t) + x) k := by
  have H (j : ℕ) (t : UnitAddCircle) : blade (base t + x) false j = blade x false j := by
    induction j with
    | zero => simp [blade,base,coord]
    | succ j ih => rw [blade,ih,blade]; simp [base,coord]
  obtain ⟨a,ha⟩ := phase_onto (conj (blade x false (n-1))) (by simp [blade_norm hn])
  refine ⟨a,fun t k hk => ?_⟩
  rw [ratio_walk hn _ hk,H,base_walk hn,base_walk hn,phase_add,ha,mul_assoc]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def cover (δ d : ℝ) (Z : ℕ → ℂ) : ℕ → ℝ
  | 0 => 0
  | k+1 => max (cover δ d Z k) (min 1 ((d-‖1-Z k‖)/(d-δ)))

theorem cover_unit (δ d : ℝ) (Z : ℕ → ℂ) (k : ℕ) :
    0 ≤ cover δ d Z k ∧ cover δ d Z k ≤ 1 := by
  induction k with
  | zero => simp [cover]
  | succ k ih => exact ⟨le_max_of_le_left ih.1,max_le ih.2 (min_le_left _ _)⟩

theorem cover_low {δ d : ℝ} (hd : δ < d) {Z : ℕ → ℂ} {k : ℕ}
    (h : ∀ i < k, d ≤ ‖1-Z i‖) : cover δ d Z k ≤ 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact max_le (ih fun i hi => h i (by omega)) (min_le_of_right_le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h k (by omega))) (sub_nonneg.mpr hd.le)))

theorem cover_high {δ d : ℝ} (hd : δ < d) {Z : ℕ → ℂ} {k i : ℕ} (hi : i < k)
    (h : ‖1-Z i‖ ≤ δ) : 1 ≤ cover δ d Z k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases H : i = k
    · subst i
      exact le_max_of_le_right (le_min le_rfl
        ((one_le_div (sub_pos.mpr hd)).mpr (by linarith)))
    · exact le_max_of_le_left (ih (by omega))

theorem cover_cont {X : Type*} [TopologicalSpace X] (δ d : ℝ)
    (Z : X → ℕ → ℂ) (hc : ∀ k, Continuous (fun x => Z x k)) (k : ℕ) :
    Continuous (fun x => cover δ d (Z x) k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact ih.max (continuous_const.min ((continuous_const.sub
      (continuous_const.sub (hc k)).norm).div_const _))

theorem cover_congr {f g : ℕ → ℂ} (δ d : ℝ) {k : ℕ} (h : ∀ i < k, f i = g i) :
    cover δ d f k = cover δ d g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cover,cover,ih (fun i hi => h i (by omega)),h k (by omega)]

variable {n : ℕ}
theorem rotate_cover (hn : 0 < n) (δ d : ℝ) :
    (∫ x : Space n, cover δ d (ratio x) n) =
    ∫ x : Space n, cover δ d (walk x) n := by
  rw [average_all base base_cont _ (cover_cont δ d ratio (ratio_cont hn) n),
    average_all base base_cont _ (cover_cont δ d walk (walk_cont hn) n)]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨a,ha⟩ := shifted_walk hn x
  exact (integral_congr_ae (ae_of_all _ (fun t => cover_congr δ d (ha t)))).trans
    (integral_add_left_eq_self (μ := volume) (fun t => cover δ d (walk (base t+x)) n) a)

theorem cover_integral (hn : 0 < n) {δ d : ℝ} (hd : δ < d) :
    (∫ x : Space n, cover δ d (ratio x) n) ≤ volume.real (avoid n d n)ᶜ := by
  rw [rotate_cover hn]
  have hm := (avoid_meas hn d n).compl
  have H (x : Space n) : cover δ d (walk x) n ≤ (avoid n d n)ᶜ.indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x ∈ (avoid n d n)ᶜ
    · rw [Set.indicator_of_mem h]; exact (cover_unit _ _ _ _).2
    · rw [Set.indicator_of_not_mem h]
      exact cover_low hd (by simpa using h)
  apply (integral_mono (int_cont (cover_cont δ d walk (walk_cont hn) n))
    ((integrable_const _).indicator hm) H).trans
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def B (n N : ℕ) (z : ℂ) : ℕ → ℂ
  | 0 => z
  | k+1 => B n N z k * mob (radius n) (z^(N^(k+1)))
def strips (n N : ℕ) (δ : ℝ) : Set Pair := {x | ∃ k < n,
    ‖B n N (phase (x true)) k - B n N (phase (x false)) (n-1-k)‖ < δ}

variable {n : ℕ}
theorem phase_multiple (x : UnitAddCircle) (m : ℕ) : phase (m • x) = phase x ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul,phase_add,ih,pow_succ]

theorem blade_powers (N : ℕ) (x : Pair) (b : Bool) {k : ℕ} (hk : k ≤ n) :
    blade (powers (n+1) N x) b k = B n N (phase (x b)) k := by
  induction k with
  | zero => simp [blade,coord,slot,powers,B]
  | succ k ih =>
    rw [blade,B,ih (by omega)]
    simp only [coord,powers,slot,min_eq_left hk,phase_multiple]

theorem chord (z w : ℂ) (hw : ‖w‖ = 1) : ‖1-z*conj w‖ = ‖z-w‖ := by
  have E : (1-z*conj w)*w = w-z := by
    rw [sub_mul,one_mul,mul_assoc,mul_comm (conj w),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,hw,one_pow,Complex.ofReal_one,mul_one]
  rw [norm_sub_rev z w,← E,norm_mul,hw,mul_one]

theorem strips_iff (hn : 0 < n) (N : ℕ) (δ : ℝ) (x : Pair) :
    x ∈ strips n N δ ↔ ∃ k < n, ‖1-ratio (powers (n+1) N x) k‖ < δ := by
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  rw [ratio,chord _ _ (blade_norm hn _ _ _),blade_powers N x true (by omega : k ≤ n),
    blade_powers N x false (by omega : n-1-k ≤ n)]

theorem strips_open (hn : 0 < n) (N : ℕ) (δ : ℝ) : IsOpen (strips n N δ) := by
  have e : strips n N δ = ⋃ k, ⋃ (_ : k < n),
      {x | ‖1-ratio (powers (n+1) N x) k‖ < δ} := by
    ext x; simp [strips_iff hn]
  rw [e]
  apply isOpen_iUnion
  intro k
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (continuous_const.sub ((ratio_cont hn k).comp (powers_cont _ _))).norm
    continuous_const

theorem strips_le (hn : 0 < n) (N : ℕ) {δ d : ℝ} (hd : δ < d) :
    volume.real (strips n N δ) ≤ ∫ x, cover δ d (ratio (powers (n+1) N x)) n := by
  have hm := (strips_open hn N δ).measurableSet
  have H (x : Pair) : (strips n N δ).indicator (fun _ => (1:ℝ)) x ≤
      cover δ d (ratio (powers (n+1) N x)) n := by
    by_cases h : x ∈ strips n N δ
    · rw [Set.indicator_of_mem h]
      obtain ⟨k,hk,hz⟩ := (strips_iff hn N δ x).mp h
      exact cover_high hd hk hz.le
    · rw [Set.indicator_of_not_mem h]
      exact (cover_unit _ _ _ _).1
  have I := integral_mono (μ := volume) ((integrable_const _).indicator hm)
    (int_cont ((cover_cont δ d ratio (ratio_cont hn) n).comp (powers_cont _ _))) H
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at I
  exact I

theorem strip_area (hn : 0 < n) {δ A : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hA : (Real.log 2 + 1) / Real.log (2/δ) < A) :
    ∀ᶠ N : ℕ in atTop, volume.real (strips n N δ) < A := by
  have hl : 0 < Real.log (2/δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  have C : ContinuousAt (fun e : ℝ => (Real.log 2+1)/Real.log (2/e)) δ :=
    continuousAt_const.div ((continuousAt_const.div continuousAt_id hd.ne').log
      (by change 2/δ ≠ 0; positivity)) hl.ne'
  have hevent : ∀ᶠ e in 𝓝[>] δ, δ < e ∧ e < 1 ∧ (Real.log 2+1)/Real.log (2/e) < A := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd'),
      mem_nhdsWithin_of_mem_nhds (C (gt_mem_nhds hA))] with e h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨e,he,hg,ha⟩ := hevent.exists
  obtain ⟨d,h₁,h₂⟩ := exists_between (show δ < e from he)
  have he' : 0 < e := by linarith
  have ht := haar_real _ (cover_cont δ d ratio (ratio_cont hn) n)
  have hb : (∫ x : Space n, cover δ d (ratio x) n) < A := by
    apply lt_of_le_of_lt (cover_integral hn h₁)
    apply lt_of_le_of_lt _ ha
    rw [le_div_iff₀ (Real.log_pos ((one_lt_div he').mpr (by linarith : e < 2))),mul_comm]
    exact walk_bound hn (hd.trans h₁) h₂ hg
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with N hN
  exact lt_of_le_of_lt (strips_le hn N h₁) hN

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
open Finset
def K (n : ℕ) (z w : ℂ) : ℂ := (n:ℂ)⁻¹ * ∑ i ∈ range n, z^i * w^(n-1-i)
@[fun_prop] theorem K_cont {X : Type*} [TopologicalSpace X] (n : ℕ) {z w : X → ℂ}
    (hz : Continuous z) (hw : Continuous w) : Continuous (fun x => K n (z x) (w x)) := by
  unfold K; fun_prop

variable {n : ℕ}
theorem K_le (hn : 0 < n) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖K n z w‖ ≤ 1 := by
  rw [K,norm_mul,norm_inv,Complex.norm_natCast]
  rw [inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_one]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range n, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [norm_mul,norm_pow,norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hz)
        (by positivity) (pow_le_one₀ (norm_nonneg _) hw)
    _ = _ := by simp

theorem K_far (hn : 0 < n) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (far : δ ≤ ‖z-w‖) : ‖K n z w‖ ≤ 2/(n*δ) := by
  rw [le_div_iff₀ (by positivity),K,norm_mul,norm_inv,Complex.norm_natCast]
  have H := norm_sub_le (z^n) (w^n)
  rw [norm_pow,norm_pow,← geom_sum₂_mul,norm_mul] at H
  rw [mul_mul_mul_comm,inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul]
  apply (mul_le_mul_of_nonneg_left far (norm_nonneg _)).trans
  linarith [pow_le_one₀ (norm_nonneg _) hz (n := n),pow_le_one₀ (norm_nonneg _) hw (n := n)]

def density (x : Space n) (i : ℕ) := K n (blade x true i) (blade x false (n-1-i))
def summand (x : Space n) (i : ℕ) :=
  coord true (i+1) x * coord false (n-i) x * density x i ^ 2
def boundary (x : Space n) := ∑ i ∈ range n, summand x i

theorem density_cont (hn : 0 < n) (i : ℕ) : Continuous (fun x : Space n => density x i) :=
  K_cont n (blade_cont hn _ _) (blade_cont hn _ _)
theorem summand_cont (hn : 0 < n) (i : ℕ) : Continuous (fun x : Space n => summand x i) :=
  ((coord_cont _ _).mul (coord_cont _ _)).mul ((density_cont hn i).pow 2)
theorem boundary_cont (hn : 0 < n) : Continuous (boundary (n := n)) :=
  continuous_finset_sum _ (fun i _ => summand_cont hn i)
theorem summand_norm (x : Space n) (i : ℕ) : ‖summand x i‖ = ‖density x i‖^2 := by
  simp [summand,norm_mul,norm_pow]

theorem density_le (hn : 0 < n) (x : Space n) (i : ℕ) : ‖density x i‖ ≤ 1 :=
  K_le hn (blade_norm hn _ _ _).le (blade_norm hn _ _ _).le

theorem boundary_far (hn : 0 < n) (N : ℕ) {δ : ℝ} (hd : 0 < δ) {x : Pair}
    (h : x ∉ strips n N δ) : ‖boundary (powers (n+1) N x)‖ ≤ 4/(n*δ^2) := by
  unfold boundary
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range n, (2/((n:ℝ)*δ))^2 := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [summand_norm]
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply K_far hn (blade_norm hn _ _ _).le (blade_norm hn _ _ _).le hd
      rw [blade_powers N x true hi'.le,blade_powers N x false (by omega : n-1-i ≤ n)]
      exact le_of_not_gt (fun e => h ⟨i,hi',e⟩)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp; ring

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
open Finset
theorem phase_mean (k : ℕ) (h : k ≠ 0) : (∫ t, phase t ^ k) = 0 := by
  simpa only [zero_pow h] using mean_value (fun z => z^k)
    (differentiableOn_id.pow _)

theorem cross_phase (i j : ℕ) (h : j < i) :
    (∫ t, phase t ^ i * conj (phase t ^ j)) = 0 := by
  have E (t : UnitAddCircle) : phase t ^ i * conj (phase t ^ j) = phase t^(i-j) := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel h.le,pow_add]
    rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,phase_norm,one_pow,
      one_pow,Complex.ofReal_one,mul_one]
  simp_rw [E]
  exact phase_mean _ (by omega)

variable {X : Type*} [TopologicalSpace X] [MeasureSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] [IsProbabilityMeasure (volume : Measure X)]
theorem energy_sum (n : ℕ) (f : ℕ → X → ℂ) (hc : ∀ i, Continuous (f i))
    (orth : ∀ i < n, ∀ j < i, (∫ x, f i x * conj (f j x)) = 0) :
    (∫ x, ‖∑ i ∈ range n, f i x‖^2) = ∑ i ∈ range n, ∫ x, ‖f i x‖^2 := by
  have H (i j : ℕ) : Integrable (fun x => f i x * conj (f j x)) :=
    int_cont ((hc i).mul (continuous_star.comp (hc j)))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
  simp only [mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => H i j))]
  apply sum_congr rfl
  intro i hi
  rw [integral_finset_sum _ (fun j _ => H i j),sum_eq_single i]
  · rw [← integral_complex_ofReal]
    simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  · intro j hj ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact orth i (mem_range.mp hi) j h
    · have h' := congrArg (starRingEnd ℂ) (orth j (mem_range.mp hj) i h)
      rw [← integral_conj,map_zero] at h'
      simpa only [map_mul,starRingEnd_self_apply,mul_comm] using h'
  · exact fun h => (h hi).elim

theorem poly_energy (n : ℕ) (c : ℕ → ℂ) :
    (∫ t, ‖∑ i ∈ range n, c i * phase t ^ i‖^2) = ∑ i ∈ range n, ‖c i‖^2 := by
  rw [energy_sum n (fun i t => c i * phase t ^ i) (fun _ => by fun_prop)]
  · simp [norm_mul,norm_pow]
  · intro i _ j h
    simp only [map_mul,mul_mul_mul_comm (c i) _ (conj (c j))]
    rw [integral_const_mul,cross_phase i j h,mul_zero]

theorem K_energy {n : ℕ} (hn : 0 < n) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (∫ t, ‖K n (phase t * z) w‖^2) = (n:ℝ)⁻¹ := by
  let c (i : ℕ) := (n:ℂ)⁻¹ * (z^i*w^(n-1-i))
  have E (t : UnitAddCircle) :
      K n (phase t * z) w = ∑ i ∈ range n, c i * phase t ^ i := by
    rw [K,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_pow]
    unfold c
    ring
  simp_rw [E]
  rw [poly_energy]
  simp only [c,norm_mul,norm_inv,Complex.norm_natCast,norm_pow,hz,hw,one_pow,one_mul,mul_one,
    sum_const,card_range,nsmul_eq_mul]
  field_simp; ring

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
open Finset
variable {n : ℕ}

theorem blade_base (hn : 0 < n) (x : Space n) (b : Bool) (t : UnitAddCircle) (i : ℕ) :
    blade (base t + x) b i = (if b = true then phase t else 1) * blade x b i := by
  induction i with
  | zero => cases b <;> simp [blade,coord,base,slot,phase_add]
  | succ i ih =>
    rw [blade,ih,blade,mul_assoc]
    have h : min (i+1) n ≠ 0 := by omega
    simp [coord,base,slot,h]

theorem density_energy (hn : 0 < n) (i : ℕ) :
    (∫ x : Space n, ‖density x i‖^2) = (n:ℝ)⁻¹ := by
  rw [average_all base base_cont _ ((density_cont hn i).norm.pow 2)]
  have H (x : Space n) : (∫ t, ‖density (base t+x) i‖^2) = (n:ℝ)⁻¹ := by
    simp only [density,blade_base hn,if_true,Bool.false_eq_true,if_false,one_mul]
    exact K_energy hn (blade_norm hn _ _ _) (blade_norm hn _ _ _)
  simp_rw [H]
  simp

def rotateAt (i : ℕ) (t : UnitAddCircle) : Space n :=
  fun p => if p.1 = true ∧ p.2.val = i+1 then t else 0

theorem blade_rotate {i k : ℕ} (_hi : i < n) (x : Space n) (t : UnitAddCircle)
    (b : Bool) (hk : b = false ∨ k ≤ i) :
    blade (rotateAt i t + x) b k = blade x b k := by
  induction k with
  | zero => simp [blade,coord,rotateAt,slot]
  | succ k ih =>
    rw [blade,ih (hk.imp_right (by omega)),blade]
    rcases hk with rfl|hk
    · simp [coord,rotateAt]
    · have h : min (k+1) n ≠ i+1 := by omega
      simp [coord,rotateAt,slot,h]

theorem summand_rotate {i j : ℕ} (hi : i < n) (x : Space n) (t : UnitAddCircle)
    (hj : j ≤ i) : summand (rotateAt i t + x) j =
      (if j = i then phase t else 1) * summand x j := by
  unfold summand density
  rw [blade_rotate hi x t true (Or.inr hj),blade_rotate hi x t false (Or.inl rfl)]
  have h : min (j+1) n = j+1 := by omega
  by_cases e : j = i
  · simp [coord,rotateAt,slot,h,phase_add,e,show min (i+1) n = i+1 by omega,mul_assoc]
  · simp [coord,rotateAt,slot,h,e]

theorem orthogonal_terms {i j : ℕ} (hi : i < n) (hj : j < i) :
    (∫ x : Space n, summand x i * conj (summand x j)) = 0 := by
  obtain ⟨t,ht⟩ := phase_onto (-1) (by simp)
  have H := integral_add_left_eq_self (μ := volume)
    (fun x : Space n => summand x i * conj (summand x j)) (rotateAt i t)
  simp only [summand_rotate hi _ t le_rfl,summand_rotate hi _ t hj.le,if_true,
    if_neg hj.ne,ht,neg_one_mul,one_mul,neg_mul,integral_neg] at H
  linear_combination -H/2

theorem boundary_energy (hn : 0 < n) : (∫ x : Space n, ‖boundary x‖^2) ≤ 1 := by
  unfold boundary
  rw [energy_sum n (fun i (x : Space n) => summand x i) (summand_cont hn)
    (fun _ hi _ hj => orthogonal_terms hi hj)]
  calc
    _ ≤ ∑ _i ∈ range n, (n:ℝ)⁻¹ := by
      apply sum_le_sum
      intro i _
      rw [← density_energy hn i]
      apply integral_mono (int_cont ((summand_cont hn i).norm.pow 2))
        (int_cont ((density_cont hn i).norm.pow 2))
      intro x
      simp only [summand_norm]
      exact pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (density_le hn _ _)) (by decide)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
open Finset
def F (n N : ℕ) (z w : ℂ) :=
  ∑ i ∈ range n, z^(N^(i+1)) * w^(N^(n-i)) *
    K n (B n N z i) (B n N w (n-1-i)) ^ 2
def traceF (n N : ℕ) (x : Pair) := F n N (phase (x true)) (phase (x false))

variable {n : ℕ}
theorem boundary_eq (n N : ℕ) (x : Pair) : boundary (powers (n+1) N x) = traceF n N x := by
  unfold boundary traceF F
  apply sum_congr rfl
  intro i hi
  have H := mem_range.mp hi
  rw [summand,density,blade_powers N x true H.le,
    blade_powers N x false (by omega : n-1-i ≤ n)]
  simp only [coord,powers,slot,min_eq_left (show i+1 ≤ n by omega),
    min_eq_left (show n-i ≤ n by omega),phase_multiple]

theorem trace_cont (hn : 0 < n) (N : ℕ) : Continuous (traceF n N) := by
  simp_rw [show traceF n N = boundary ∘ powers (n+1) N from funext (fun x => (boundary_eq n N x).symm)]
  exact (boundary_cont hn).comp (powers_cont _ _)

theorem trace_square (hn : 0 < n) :
    ∀ᶠ N : ℕ in atTop, (∫ x, ‖traceF n N x‖^2) < 2 := by
  have H := haar_real _ ((boundary_cont hn).norm.pow 2)
  have ht := H.eventually (gt_mem_nhds ((boundary_energy hn).trans_lt (by norm_num : (1:ℝ) < 2)))
  simpa only [boundary_eq,Set.mem_Iio] using ht

theorem trace_bound (hn : 0 < n) (N : ℕ) {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t) :
    (∫ x, ‖traceF n N x‖) ≤ t*(∫ x, ‖traceF n N x‖^2) +
      volume.real (strips n N δ) * t⁻¹ + 4/(n*δ^2) := by
  have hm := (strips_open hn N δ).measurableSet
  have hc := (trace_cont hn N).norm
  have H (x : Pair) : ‖traceF n N x‖ ≤ t*‖traceF n N x‖^2 +
      (strips n N δ).indicator (fun _ => t⁻¹) x + 4/(n*δ^2) := by
    by_cases h : x ∈ strips n N δ
    · rw [Set.indicator_of_mem h]
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_of_mul_le_mul_left _ ht
      rw [mul_add,mul_inv_cancel₀ ht.ne']
      nlinarith only [sq_nonneg (t*‖traceF n N x‖-1),sq_nonneg (t*‖traceF n N x‖)]
    · rw [Set.indicator_of_not_mem h,add_zero,← boundary_eq]
      exact le_add_of_nonneg_of_le (by positivity) (boundary_far hn N hd h)
  have H₁ : Integrable (fun x => t*‖traceF n N x‖^2) := (int_cont (hc.pow 2)).const_mul _
  have H₂ := (integrable_const (μ := (volume : Measure Pair)) t⁻¹).indicator hm
  have J := integral_mono (int_cont hc) ((H₁.add H₂).add (integrable_const _)) H
  erw [integral_add (H₁.add H₂) (integrable_const _)] at J
  simp only [Pi.add_apply] at J
  erw [integral_add H₁ H₂,integral_indicator hm,integral_const_mul,setIntegral_const,integral_const,
    smul_eq_mul,smul_eq_mul,measureReal_univ_eq_one,one_mul] at J
  exact J

theorem small_tests {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      volume.real (strips n N δ) < ε ∧ (∫ x, ‖traceF n N x‖) < ε ∧
        (∫ x, ‖traceF n N x‖^2) < 2 := by
  let t := ε/4
  have ht : 0 < t := by unfold t; positivity
  let A := min ε (t^2)
  have ha : 0 < A := by unfold A; positivity
  let δ := Real.exp (-((Real.log 2+1)/A))
  have L : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < δ := Real.exp_pos _
  have hd' : δ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have eq : Real.log (2/δ) = Real.log 2 + (Real.log 2+1)/A := by
    rw [Real.log_div (by norm_num) hd.ne']; unfold δ; rw [Real.log_exp,sub_neg_eq_add]
  have hA : (Real.log 2+1)/Real.log (2/δ) < A := by
    rw [eq,div_lt_iff₀ (by positivity),mul_add,mul_div_cancel₀ _ ha.ne']
    linarith [mul_pos ha L]
  refine ⟨δ,hd,hd',?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (4/(t*δ^2)))] with n hn hn'
  filter_upwards [strip_area hn hd hd' hA,trace_square hn] with N hN h₂
  refine ⟨hN.trans_le (min_le_left _ _),?_,h₂⟩
  have h₃ : volume.real (strips n N δ)*t⁻¹ < t := by
    rw [← div_eq_mul_inv,div_lt_iff₀ ht,← sq]
    exact hN.trans_le (min_le_right _ _)
  have h₄ : 4/((n:ℝ)*δ^2) < t := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hn'
    linarith only [hn']
  apply lt_of_le_of_lt (trace_bound hn N hd ht)
  linarith only [mul_lt_mul_of_pos_left h₂ ht,h₃,h₄,show ε=4*t by unfold t;ring]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
open Finset
def D (n : ℕ) (z : ℂ) : ℂ := (n:ℂ)⁻¹ * ∑ i ∈ range n, z^i
@[fun_prop] theorem D_cont (n : ℕ) : Continuous (D n) := by unfold D; fun_prop

theorem K_norm_ratio (n : ℕ) (z w : ℂ) (hw : ‖w‖ = 1) : ‖K n z w‖ = ‖D n (z*conj w)‖ := by
  have E : K n z w = D n (z*conj w) * w^(n-1) := by
    rw [K,D,mul_assoc,sum_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [mul_pow,mul_assoc]
    conv_rhs => rhs; rhs; rw [← Nat.add_sub_of_le (by omega : i ≤ n-1),pow_add]
    rw [← mul_assoc (conj w ^ i),← mul_pow (conj w),mul_comm (conj w),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      hw,one_pow,Complex.ofReal_one,one_pow,one_mul]
  rw [E,norm_mul,norm_pow,hw,one_pow,mul_one]

variable {X : Type*} [TopologicalSpace X] [MeasureSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] [IsProbabilityMeasure (volume : Measure X)]
structure Uniform (Z : X → ℂ) : Prop where
  cont : Continuous Z
  unit : ∀ x, ‖Z x‖ = 1
  moment : ∀ k : ℕ, k ≠ 0 → (∫ x, Z x ^ k) = 0

variable {Z : X → ℂ} (h : Uniform Z)
include h
omit [OpensMeasurableSpace X] [CompactSpace X] [IsProbabilityMeasure (volume : Measure X)] in
theorem orth_moment {i j : ℕ} (hj : j < i) :
    (∫ x, Z x ^ i * conj (Z x ^ j)) = 0 := by
  have E (x : X) : Z x ^ i * conj (Z x ^ j) = Z x^(i-j) := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hj.le,pow_add]
    rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,h.unit,one_pow,
      one_pow,Complex.ofReal_one,mul_one]
  simp_rw [E]
  exact h.moment _ (by omega)

theorem D_energy {n : ℕ} (hn : 0 < n) :
    (∫ x, ‖D n (Z x)‖^2) = (n:ℝ)⁻¹ := by
  simp only [D,norm_mul,mul_pow,integral_const_mul,norm_inv,Complex.norm_natCast]
  rw [energy_sum n (fun i x => Z x^i) (fun i => h.cont.pow i) (fun _ _ _ hij => orth_moment h hij)]
  simp [norm_pow,h.unit]
  field_simp
  ring

theorem reproduces {i m : ℕ} (hi : i < m) :
    (∫ x, Z x ^ i * conj (D m (Z x))) = (m:ℂ)⁻¹ := by
  simp only [D,map_mul,map_inv₀,map_natCast,map_sum,mul_left_comm (Z _^i) (m:ℂ)⁻¹,
    integral_const_mul]
  simp only [mul_sum]
  have C (j : ℕ) : Integrable (fun x => Z x^i * conj (Z x^j)) :=
    int_cont ((h.cont.pow i).mul (continuous_star.comp (h.cont.pow j)))
  rw [integral_finset_sum _ (fun j _ => C j),sum_eq_single i]
  · simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,h.unit,one_pow]
    simp
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with H|H
    · exact orth_moment h H
    · have h' := congrArg (starRingEnd ℂ) (orth_moment h H)
      rw [← integral_conj,map_zero] at h'
      simpa only [map_mul,starRingEnd_self_apply,mul_comm] using h'
  · exact fun H => (H (mem_range.mpr hi)).elim

theorem reproduce_square {n : ℕ} (hn : 0 < n) :
    (∫ x, D n (Z x)^2 * conj (D (2*n) (Z x))) = ((2*n:ℕ):ℂ)⁻¹ := by
  let G (i j : ℕ) (x : X) := Z x^(i+j) * conj (D (2*n) (Z x))
  have C (i j : ℕ) : Integrable (G i j) :=
    int_cont ((h.cont.pow _).mul (continuous_star.comp ((D_cont _).comp h.cont)))
  have E (x : X) : D n (Z x)^2 * conj (D (2*n) (Z x)) =
      (n:ℂ)⁻¹ ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, G i j x := by
    conv_lhs => lhs; rw [D,mul_pow,sq (∑ i ∈ range n, Z x ^ i)]
    rw [mul_assoc,sum_mul,sum_mul]
    simp only [G,mul_sum,sum_mul,pow_add]
  simp_rw [E]
  rw [integral_const_mul,integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => C i j))]
  have H (i : ℕ) (hi : i ∈ range n) :
      (∫ x, ∑ j ∈ range n, G i j x) = ∑ _j ∈ range n, ((2*n:ℕ):ℂ)⁻¹ := by
    rw [integral_finset_sum _ (fun j _ => C i j)]
    apply sum_congr rfl
    intro j hj
    exact reproduces h (i := i+j) (by have := mem_range.mp hi; have := mem_range.mp hj; omega)
  rw [sum_congr rfl H]
  simp only [sum_const,card_range,nsmul_eq_mul]
  rw [← mul_assoc (n:ℂ) (n:ℂ), ← sq, inv_pow, ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')),one_mul]
end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {X : Type*} [TopologicalSpace X] [MeasureSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] [IsProbabilityMeasure (volume : Measure X)]
theorem fourth {Z : X → ℂ} (h : Uniform Z) {n : ℕ} (hn : 0 < n) :
    (2*(n:ℝ))⁻¹ ≤ ∫ x, ‖D n (Z x)‖^4 := by
  let f (x : X) := D n (Z x)
  let g (x : X) := D (2*n) (Z x)
  have hc : Continuous f := (D_cont _).comp h.cont
  have hd : Continuous g := (D_cont _).comp h.cont
  have H := norm_integral_le_integral_norm (μ := volume) (fun x => f x ^ 2 * conj (g x))
  have C : Integrable (fun x => ‖f x ^ 2 * conj (g x)‖) :=
    int_cont (((hc.pow 2).mul (continuous_star.comp hd)).norm)
  have P (x : X) : ‖f x ^ 2 * conj (g x)‖ ≤ (‖f x‖^4+‖g x‖^2)/2 := by
    rw [norm_mul,norm_pow,RCLike.norm_conj]
    nlinarith only [sq_nonneg (‖f x‖^2-‖g x‖)]
  have I := H.trans (integral_mono C (int_cont
    (((hc.norm.pow 4).add (hd.norm.pow 2)).div_const (2:ℝ))) P)
  rw [integral_div,integral_add (int_cont (hc.norm.pow 4)) (int_cont (hd.norm.pow 2))] at I
  unfold f g at I
  rw [reproduce_square h hn,D_energy h (by omega : 0 < 2*n),norm_inv,Complex.norm_natCast,
    Nat.cast_mul,Nat.cast_ofNat] at I
  linarith only [I]

variable {n : ℕ}
theorem B_unit (hn : 0 < n) (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    ‖B n N z k‖ = 1 := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [B,norm_mul,ih,one_mul,mob_norm (radius_pos n).le (radius_lt hn) (by simp [norm_pow,hz])]

theorem B_le (hn : 0 < n) (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖B n N z k‖ ≤ 1 := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [B,norm_mul]
    exact mul_le_one₀ ih (norm_nonneg _)
      (mob_le (radius_pos n).le (radius_lt hn) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz))

theorem B_diff (hn : 0 < n) (N k : ℕ) :
    DifferentiableOn ℂ (fun z => B n N z k) disc := by
  induction k with
  | zero => exact differentiableOn_id
  | succ k ih =>
    simp only [B]
    apply ih.mul
    apply DifferentiableOn.div
    · fun_prop
    · fun_prop
    · intro z hz
      exact den_ne (radius_pos n).le (radius_lt hn)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (disc_norm hz))
theorem B_zero (n N k : ℕ) : B n N 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [B,ih,zero_mul]
theorem B_cont (hn : 0 < n) (N k : ℕ) {Y : Type*} [TopologicalSpace Y] {z : Y → ℂ}
    (hc : Continuous z) (hu : ∀ y, ‖z y‖ ≤ 1) : Continuous (fun y => B n N (z y) k) :=
  (B_diff hn N k).continuousOn.comp_continuous hc (fun y => by
    simpa [disc,Metric.mem_closedBall] using hu y)

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {n : ℕ}

def angle (n N i : ℕ) (x : Pair) :=
  B n N (phase (x true)) i * conj (B n N (phase (x false)) (n-1-i))
def weight (n N i : ℕ) (x : Pair) :=
  ‖K n (B n N (phase (x true)) i) (B n N (phase (x false)) (n-1-i))‖^2

theorem uniform_angle (hn : 0 < n) (N i : ℕ) : Uniform (angle n N i) := by
  have H (b : Bool) (k : ℕ) : Continuous (fun x : Pair => B n N (phase (x b)) k) :=
    B_cont hn N k (phase_cont.comp (continuous_apply b)) (fun x => (phase_norm _).le)
  have hc : Continuous (angle n N i) := (H true i).mul (continuous_star.comp (H false _))
  refine ⟨hc,fun x => ?_,fun k hk => ?_⟩
  · simp [angle,norm_mul,B_unit hn N (phase_norm _)]
  let v (t : UnitAddCircle) : Pair := fun b => if b then t else 0
  have hv : Continuous v := by
    apply continuous_pi
    intro b
    cases b <;> simp [v,continuous_const,continuous_id']
  let g (t : UnitAddCircle) (x : Pair) := angle n N i (v t+x) ^ k
  have key (x : Pair) : (∫ t, g t x) = 0 := by
    let a := phase (x true)
    let w := conj (B n N (phase (x false)) (n-1-i))
    have hu : ‖a‖ = 1 := phase_norm _
    have hd : DifferentiableOn ℂ (fun z => B n N (z*a) i) disc :=
      (B_diff hn N i).comp (differentiableOn_id.mul_const a) (by
        intro z hz
        simpa [disc,Metric.mem_closedBall,norm_mul,hu] using disc_norm hz)
    have E := mean_value (fun z => (B n N (z*a) i*w)^k) ((hd.mul_const w).pow k)
    simpa [g,v,angle,phase_add,a,w,B_zero,zero_pow hk] using E
  have C : Continuous (Function.uncurry g) :=
    (hc.comp ((hv.comp continuous_fst).add continuous_snd)).pow k
  have E := integral_integral_swap (μ := volume) (ν := volume) (f := g) (int_cont C)
  have R (t : UnitAddCircle) : (∫ x, g t x) = ∫ x, angle n N i x ^ k :=
    integral_add_left_eq_self (μ := volume) (fun x => angle n N i x ^ k) (v t)
  simpa only [R,key,integral_const,measureReal_univ_eq_one,one_smul] using E

theorem weight_eq (hn : 0 < n) (N i : ℕ) (x : Pair) :
    weight n N i x = ‖D n (angle n N i x)‖^2 := by
  rw [weight,K_norm_ratio _ _ _ (B_unit hn _ (phase_norm _) _),angle]

theorem weight_cont (hn : 0 < n) (N i : ℕ) : Continuous (weight n N i) := by
  have E : weight n N i = fun x => ‖D n (angle n N i x)‖^2 := funext (weight_eq hn N i)
  rw [E]
  exact ((D_cont _).comp (uniform_angle hn N i).cont).norm.pow 2

theorem torus_mass (hn : 0 < n) (N i : ℕ) :
    (∫ x, weight n N i x) = (n:ℝ)⁻¹ := by
  simp_rw [weight_eq hn]
  exact D_energy (uniform_angle hn N i) hn

theorem torus_lower (hn : 0 < n) (N i : ℕ) :
    (2*(n:ℝ))⁻¹ ≤ ∫ x, (weight n N i x)^2 := by
  simp_rw [weight_eq hn,← pow_mul]
  exact fourth (uniform_angle hn N i) hn

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {n : ℕ}
def rho (N a : ℕ) := Real.exp (-1/(N:ℝ)^a)
def shrink (t : ℝ) (a : ℕ) : ℂ := (Real.exp (-(|t|^a)) : ℂ)
def radialB (b : Bool) (a : ℕ) (t : ℝ) (x : Space n) : ℕ → ℂ
  | 0 => shrink t a * coord b 0 x
  | j+1 => radialB b a t x j * mob (radius n)
      (shrink t (a-(j+1)) * coord b (j+1) x)
def radialWeight (i : ℕ) (t : ℝ) (x : Space n) :=
  ‖K n (radialB true (i+1) t x i) (radialB false (n-i) t x (n-1-i))‖^2

@[fun_prop] theorem shrink_cont (a : ℕ) : Continuous (fun t => shrink t a) := by
  unfold shrink; fun_prop
theorem shrink_le (t : ℝ) (a : ℕ) : ‖shrink t a‖ ≤ 1 := by
  rw [shrink,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by simp)

theorem radial_cont (hn : 0 < n) (b : Bool) (a k : ℕ) :
    Continuous (fun p : ℝ × Space n => radialB b a p.1 p.2 k) := by
  induction k with
  | zero => exact ((shrink_cont _).comp continuous_fst).mul ((coord_cont _ _).comp continuous_snd)
  | succ k ih =>
    simp only [radialB,mob]
    refine ih.mul (Continuous.div (by fun_prop) (by fun_prop) ?_)
    intro p
    exact den_ne (radius_pos n).le (radius_lt hn)
      (by rw [norm_mul,coord_norm,mul_one]; exact shrink_le _ _)

theorem radial_zero (b : Bool) (x : Space n) {k a : ℕ} (h : k < a) :
    radialB b a 0 x k = blade x b k := by
  induction k with
  | zero => simp [radialB,blade,shrink,zero_pow (show a ≠ 0 by omega)]
  | succ k ih =>
    rw [radialB,blade,ih (by omega)]
    simp [shrink,zero_pow (show a-(k+1) ≠ 0 by omega)]

theorem rho_match {N a k : ℕ} (hN : 0 < N) (hk : k ≤ a) :
    (rho N a:ℂ)^(N^k) = shrink (N:ℝ)⁻¹ (a-k) := by
  rw [rho,← Complex.ofReal_pow,← Real.exp_nat_mul,shrink,abs_of_nonneg (by positivity),
    Nat.cast_pow,inv_pow]
  congr 2
  conv_lhs => rhs; rhs; rw [← Nat.add_sub_of_le hk,pow_add]
  field_simp

theorem radial_actual (b : Bool) (x : Pair) {k a N : ℕ} (hN : 0 < N)
    (hk : k < a) (ha : a ≤ n) :
    radialB b a (N:ℝ)⁻¹ (powers (n+1) N x) k = B n N (rho N a * phase (x b)) k := by
  induction k with
  | zero =>
    have H := rho_match hN (Nat.zero_le a)
    simp only [pow_zero,pow_one,Nat.sub_zero] at H
    rw [radialB,B,← H]
    simp [coord,powers,slot]
  | succ k ih =>
    rw [radialB,B,ih (by omega),mul_pow,rho_match hN hk.le]
    simp only [coord,powers,slot,min_eq_left (by omega : k+1 ≤ n),phase_multiple]

theorem radial_uniform (hn : 0 < n) {i : ℕ} (hi : i < n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Pair, weight n N i x - ε ≤
      ‖K n (B n N (rho N (i+1) * phase (x true)) i)
        (B n N (rho N (n-i) * phase (x false)) (n-1-i))‖^2 := by
  let G : C(ℝ × Space n,ℝ) :=
    ⟨fun p => radialWeight i p.1 p.2, (K_cont n (radial_cont hn _ _ _)
      (radial_cont hn _ _ _)).norm.pow 2⟩
  have C : Tendsto (fun N : ℕ => G.curry (N:ℝ)⁻¹) atTop (𝓝 (G.curry 0)) :=
    G.curry.continuous.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Metric.tendsto_nhds.mp C ε he,eventually_gt_atTop 0] with N h hN
  intro x
  have H := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist
    (powers (n+1) N x)) h
  change dist (radialWeight i (N:ℝ)⁻¹ (powers (n+1) N x))
    (radialWeight i 0 (powers (n+1) N x)) < ε at H
  unfold radialWeight at H
  rw [radial_actual _ _ hN (Nat.lt_succ_self i) hi,
      radial_actual _ _ hN (by omega : n-1-i < n-i) (by omega),
      radial_zero _ _ (Nat.lt_succ_self i),radial_zero _ _ (by omega : n-1-i < n-i),
      blade_powers N _ true hi.le,blade_powers N _ false (by omega : n-1-i ≤ n),
      Real.dist_eq,abs_lt] at H
  unfold weight
  linarith only [H.1]
end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
open Finset
def point (n N i : ℕ) (x : Pair) : ℂ × ℂ :=
  (rho N (i+1) * phase (x true), rho N (n-i) * phase (x false))

def termF (n N : ℕ) (p : ℂ × ℂ) (j : ℕ) :=
  p.1 ^ (N^(j+1)) * p.2 ^ (N^(n-j)) *
    K n (B n N p.1 j) (B n N p.2 (n-1-j)) ^ 2

theorem rho_norm (N a : ℕ) (z : UnitAddCircle) :
    ‖(rho N a:ℂ) * phase z‖ = rho N a := by
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,rho,abs_of_pos (Real.exp_pos _)]
theorem rho_le (N a : ℕ) : rho N a ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
theorem rho_hit {N : ℕ} (hN : 0 < N) (a : ℕ) : (rho N a)^(N^a) = Real.exp (-1) := by
  rw [rho,← Real.exp_nat_mul,Nat.cast_pow,mul_div_cancel₀ _ (by positivity)]
theorem rho_miss {N a b : ℕ} (hN : 0 < N) (h : a < b) :
    (rho N a)^(N^b) ≤ (N:ℝ)⁻¹ := by
  have H := pow_le_pow_of_le_one (show 0 ≤ rho N a from (Real.exp_pos _).le) (rho_le N a)
    (Nat.pow_le_pow_right hN (show a+1 ≤ b from h))
  apply H.trans
  rw [pow_succ,pow_mul,rho_hit hN,← Real.exp_nat_mul,mul_neg_one,Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (by linarith [Real.add_one_le_exp (N:ℝ)])

variable {n N i : ℕ}
theorem small_term (hn : 0 < n) (hN : 0 < N) (hi : i < n) {j : ℕ} (hj : j < n)
    (hne : j ≠ i) (x : Pair) : ‖termF n N (point n N i x) j‖ ≤ (N:ℝ)⁻¹ := by
  have hx : ‖(point n N i x).1‖ ≤ 1 := (rho_norm _ _ _).trans_le (rho_le _ _)
  have hy : ‖(point n N i x).2‖ ≤ 1 := (rho_norm _ _ _).trans_le (rho_le _ _)
  rw [termF,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow]
  apply le_trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) (K_le hn (B_le hn _ hx _) (B_le hn _ hy _))))
  rcases lt_or_gt_of_ne hne with h|h
  · apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hx)).trans
    simp only [point,rho_norm]
    exact rho_miss hN (by omega)
  · apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hy)).trans
    simp only [point,rho_norm]
    exact rho_miss hN (by omega)

theorem tail_small (hn : 0 < n) (hN : 0 < N) (hi : i < n) (x : Pair) :
    ‖∑ j ∈ (range n).erase i, termF n N (point n N i x) j‖ ≤ (n:ℝ) * (N:ℝ)⁻¹ := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun j hj => small_term hn hN hi (mem_range.mp (mem_erase.mp hj).2)
    (mem_erase.mp hj).1 x)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    ((card_le_card (erase_subset i (range n))).trans_eq (card_range n))) (by positivity)

def height := Real.exp (-2) / 16
theorem height_pos : 0 < height := by unfold height; positivity

theorem interior (hn : 0 < n) (hi : i < n) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Pair, 1/4 ≤ weight n N i x →
    height ≤ ‖F n N (point n N i x).1 (point n N i x).2‖ := by
  have T : Tendsto (fun N : ℕ => (n:ℝ) * (N:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (n:ℝ))
  filter_upwards [radial_uniform hn hi (by norm_num : (0:ℝ) < 1/8),
    T.eventually (gt_mem_nhds height_pos),eventually_gt_atTop 0] with N h ht hN
  intro x hx
  let p := point n N i x
  have H : 2*height ≤ ‖termF n N p i‖ := by
    rw [termF,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow]
    unfold p
    simp only [point,rho_norm,rho_hit hN,← Real.exp_add,show (-1:ℝ)+ -1 = -2 by norm_num]
    unfold height
    have hh := h x
    linarith only [mul_le_mul_of_nonneg_left ((show (1:ℝ)/8 ≤ weight n N i x - 1/8 by linarith).trans hh)
      (Real.exp_pos (-2)).le]
  change height ≤ ‖∑ j ∈ range n, termF n N p j‖
  rw [← add_sum_erase _ _ (mem_range.mpr hi)]
  have e := (tail_small hn hN hi x).trans_lt ht
  change ‖∑ j ∈ (range n).erase i, termF n N p j‖ < height at e
  have l := norm_sub_le (termF n N p i + ∑ j ∈ (range n).erase i, termF n N p j)
    (∑ j ∈ (range n).erase i, termF n N p j)
  rw [add_sub_cancel_right] at l
  linarith only [e,H,l]
end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
open Finset
open scoped ENNReal
abbrev Bidisk := ↥({p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} : Set (ℂ × ℂ))

variable {n N : ℕ}

theorem rho_lt (hN : 0 < N) (a : ℕ) : rho N a < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))

def atRadius (n : ℕ) (hN : 0 < N) (i : ℕ) (x : Pair) : Bidisk :=
  ⟨point n N i x,by simp only [Set.mem_setOf_eq,point,rho_norm]; exact ⟨rho_lt hN _,rho_lt hN _⟩⟩
theorem atRadius_cont (n : ℕ) (hN : 0 < N) (i : ℕ) : Continuous (atRadius n hN i) := by
  apply Continuous.subtype_mk
  unfold point
  fun_prop

def testFun (n N : ℕ) (p : Bidisk) := F n N p.val.1 p.val.2

theorem test_cont (hn : 0 < n) (N : ℕ) : Continuous (testFun n N) := by
  have C₁ : Continuous (fun p : Bidisk => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have C₂ : Continuous (fun p : Bidisk => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  unfold testFun F
  apply continuous_finset_sum
  intro i _
  exact ((C₁.pow _).mul (C₂.pow _)).mul ((K_cont n
    (B_cont hn N i C₁ (fun p => p.property.1.le))
    (B_cont hn N _ C₂ (fun p => p.property.2.le))).pow 2)

def modelMeasure (n : ℕ) (hN : 0 < N) : Measure Bidisk :=
  ∑ i ∈ range n, (volume.withDensity (fun x => ENNReal.ofReal (weight n N i x))).map
    (atRadius n hN i)

theorem weight_nn (n N i : ℕ) (x : Pair) : 0 ≤ weight n N i x := sq_nonneg _
theorem weight_le (hn : 0 < n) (N i : ℕ) (x : Pair) : weight n N i x ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (K_le hn (B_unit hn _ (phase_norm _) _).le
    (B_unit hn _ (phase_norm _) _).le)

theorem model_apply (hn : 0 < n) (hN : 0 < N) {s : Set Bidisk} (hs : MeasurableSet s) :
    modelMeasure n hN s = ENNReal.ofReal
      (∑ i ∈ range n, ∫ x in (atRadius n hN i) ⁻¹' s, weight n N i x) := by
  rw [modelMeasure,Measure.finset_sum_apply,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => integral_nonneg (weight_nn n N i))]
  apply sum_congr rfl
  intro i _
  have M := (atRadius_cont n hN i).measurable
  rw [Measure.map_apply M hs,withDensity_apply _ (M hs),
    ofReal_integral_eq_lintegral_ofReal (int_cont (weight_cont hn N i))
    (ae_of_all _ (weight_nn n N i))]

theorem model_prob (hn : 0 < n) (hN : 0 < N) : IsProbabilityMeasure (modelMeasure n hN) := by
  constructor
  rw [model_apply hn hN MeasurableSet.univ]
  simp only [Set.preimage_univ,Measure.restrict_univ,torus_mass hn,sum_const,card_range,
    nsmul_eq_mul,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),ENNReal.ofReal_one]

theorem level_mass (hn : 0 < n) (i : ℕ) {s : Set Pair} (hs : MeasurableSet s)
    (H : ∀ x : Pair, 1/4 ≤ weight n N i x → x ∈ s) :
    1/(4*n:ℝ) ≤ ∫ x in s, weight n N i x := by
  have C := weight_cont hn N i
  have I : Integrable (weight n N i) := int_cont C
  have h (x : Pair) : (weight n N i x)^2 ≤
      (1/4:ℝ) * weight n N i x + s.indicator (weight n N i) x := by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      nlinarith [weight_le hn N i x,weight_nn n N i x]
    · rw [Set.indicator_of_not_mem hx]
      have := lt_of_not_ge (mt (H x) hx)
      nlinarith [weight_nn n N i x]
  have h' := (torus_lower hn N i).trans (integral_mono (int_cont (C.pow 2))
    ((I.const_mul _).add (I.indicator hs)) h)
  erw [integral_add (I.const_mul _) (I.indicator hs),integral_const_mul,
    integral_indicator hs,torus_mass hn] at h'
  rw [show (1:ℝ)/(4*n) = (2*(n:ℝ))⁻¹ - 1/4*(n:ℝ)⁻¹ by field_simp; ring]
  linarith only [h']

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
open Finset
open scoped ENNReal
def largeSet (n N : ℕ) := {p : Bidisk | height ≤ ‖testFun n N p‖}

theorem large_meas {n : ℕ} (hn : 0 < n) (N : ℕ) : MeasurableSet (largeSet n N) :=
  measurableSet_le measurable_const (test_cont hn N).norm.measurable

theorem large_test {n : ℕ} (hn : 0 < n) :
    ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
      ENNReal.ofReal (1/4) ≤ modelMeasure n hN (largeSet n N) := by
  have H : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range n, ∀ x : Pair, 1/4 ≤ weight n N i x →
      height ≤ ‖F n N (point n N i x).1 (point n N i x).2‖ :=
    (eventually_all_finset _).mpr (fun i hi => interior hn (mem_range.mp hi))
  filter_upwards [H] with N h
  intro hN
  rw [model_apply hn hN (large_meas hn N)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ∑ _i ∈ range n, 1/(4*n:ℝ) := by
      rw [sum_const,card_range,nsmul_eq_mul]; field_simp
    _ ≤ _ := sum_le_sum fun i hi => level_mass hn i
      ((atRadius_cont n hN i).measurable (large_meas hn N)) (h i hi)

theorem finite_tests {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∃ hN : 0 < N,
      IsProbabilityMeasure (modelMeasure n hN) ∧ (∫ x, ‖traceF n N x‖) < ε ∧
      (∫ x, ‖traceF n N x‖^2) < 2 ∧
      ENNReal.ofReal (1/4) ≤ modelMeasure n hN {p | height ≤ ‖testFun n N p‖} := by
  obtain ⟨_,_,_,H⟩ := small_tests he
  filter_upwards [H,eventually_gt_atTop 0] with n ht hn
  filter_upwards [ht,large_test hn,eventually_gt_atTop 0] with N h h₁ hN
  exact ⟨hN,model_prob hn hN,h.2.1,h.2.2,h₁ hN⟩

theorem model_square {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (f : Bidisk → ℂ) (hf : Continuous f) :
    eLpNorm f 2 (modelMeasure n hN) ^ 2 = ENNReal.ofReal
    (∑ i ∈ range n, ∫ x, weight n N i x * ‖f (atRadius n hN i x)‖^2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp), ENNReal.toReal_ofNat,
    one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0),
    modelMeasure,lintegral_finset_sum_measure,ENNReal.ofReal_sum_of_nonneg (by
      intro i _
      exact integral_nonneg (fun x => mul_nonneg (weight_nn n N i x) (sq_nonneg _)))]
  apply sum_congr rfl
  intro i _
  have M := (atRadius_cont n hN i).measurable
  have C := weight_cont hn N i
  have I := int_cont (μ := volume) (C.mul ((hf.comp (atRadius_cont n hN i)).norm.pow 2))
  have J : Measurable (fun x => ‖f x‖ₑ ^ (2:ℝ)) := by fun_prop
  erw [lintegral_map J M,lintegral_withDensity_eq_lintegral_mul _ C.measurable.ennreal_ofReal (J.comp M)]
  erw [ofReal_integral_eq_lintegral_ofReal I
    (ae_of_all _ (fun x => mul_nonneg (weight_nn n N i x) (sq_nonneg _)))]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,Function.comp_apply,ENNReal.ofReal_mul (weight_nn n N i x),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,ENNReal.rpow_two]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

abbrev Lsq := Lp ℂ 2 (volume : Measure Pair)
def mon (i j : ℕ) : Lsq := mFourierLp 2 (fun b : Bool => if b then i else j)
def spanP := Submodule.span ℂ (Set.range (fun p : ℕ × ℕ => mon p.1 p.2))
def H2sub : Submodule ℂ Lsq := spanP.topologicalClosure
abbrev H2 := ↥H2sub
instance fullH2 : CompleteSpace H2 :=
  (Submodule.isClosed_topologicalClosure spanP).completeSpace_coe
def basis (i j : ℕ) : H2 := ⟨mon i j,Submodule.le_topologicalClosure _
  (Submodule.subset_span (Set.mem_range.mpr ⟨(i,j),rfl⟩) : mon i j ∈ spanP)⟩

theorem mon_ae (i j : ℕ) : ∀ᵐ x, mon i j x = phase (x true)^i * phase (x false)^j := by
  filter_upwards [coeFn_mFourierLp 2 (fun b : Bool => if b then (i:ℤ) else j)] with x hx
  unfold mon
  rw [hx,mFourier,ContinuousMap.coe_mk,Fintype.prod_bool]
  simp only [Bool.false_eq_true,if_false,if_true,fourier_apply,natCast_zsmul]
  exact congrArg₂ (· * ·) (phase_multiple _ i) (phase_multiple _ j)

theorem basis_orth {i j k l : ℕ} (h : i ≠ k ∨ j ≠ l) :
    ⟪basis i j,basis k l⟫_ℂ = 0 := by
  change ⟪mon i j,mon k l⟫_ℂ = 0
  apply orthonormal_mFourier.2
  intro e
  have E := congrFun e true
  have G := congrFun e false
  simp at E G
  exact h.elim (fun h => h E) (fun h => h G)

def rot (b : Bool) (x : Pair) := phase (x b)
@[fun_prop] theorem rot_cont (b : Bool) : Continuous (rot b) :=
  phase_cont.comp (continuous_apply b)
theorem rot_mem (b : Bool) (f : Lsq) : MemLp (fun x => rot b x * f x) 2 := by
  apply (Lp.memLp f).of_le ((rot_cont b).aestronglyMeasurable.mul (Lp.memLp f).1)
  exact ae_of_all _ (by intro x; simp [rot,norm_mul])
def twist (b : Bool) (f : Lsq) := (rot_mem b f).toLp _
theorem twist_ae (b : Bool) (f : Lsq) : ∀ᵐ x, twist b f x = rot b x * f x :=
  (rot_mem b f).coeFn_toLp
def twistIso (b : Bool) : Iso Lsq where
  toFun := twist b
  map_add' f g := by
    apply Lp.ext
    filter_upwards [twist_ae b (f+g),Lp.coeFn_add f g, Lp.coeFn_add (twist b f) (twist b g),
      twist_ae b f,twist_ae b g] with x h hf he ha hb
    simp only [h,hf,he,Pi.add_apply,ha,hb,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [twist_ae b (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (twist b f),
      twist_ae b f] with x h hf he ha
    simp only [h,hf,he,Pi.smul_apply,ha,smul_eq_mul,RingHom.id_apply,mul_left_comm]
  norm_map' f := by
    have H : ∀ᵐ x, ‖twist b f x‖ = ‖f x‖ := by
      filter_upwards [twist_ae b f] with x h
      rw [h,norm_mul,rot,phase_norm,one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (H.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (H.mono fun _ h => h.ge))

theorem twist_mon (b : Bool) (i j : ℕ) :
    twistIso b (mon i j) = if b then mon (i+1) j else mon i (j+1) := by
  change twist b _ = _
  cases b
  · apply Lp.ext
    filter_upwards [twist_ae false (mon i j),mon_ae i j,mon_ae i (j+1)] with x h h' e
    simp only [Bool.false_eq_true,if_false,h,h',e,rot,pow_succ]
    ring
  · apply Lp.ext
    filter_upwards [twist_ae true (mon i j),mon_ae i j,mon_ae (i+1) j] with x h h' e
    simp only [if_true,h,h',e,rot,pow_succ]
    ring

theorem twist_mem (b : Bool) (f : H2) : twistIso b f.val ∈ H2sub := by
  let V := H2sub.comap (twistIso b).toLinearMap
  have H : H2sub ≤ V := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j⟩,rfl⟩
      change twistIso b (mon i j) ∈ H2sub
      rw [twist_mon]
      split
      · exact (basis (i+1) j).property
      · exact (basis i (j+1)).property
    · exact (Submodule.isClosed_topologicalClosure _).preimage (twistIso b).continuous
  exact H f.property

def axis (b : Bool) : Iso H2 where
  toFun f := ⟨twistIso b f.val,twist_mem b f⟩
  map_add' x y := Subtype.ext (map_add (twistIso b) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (twistIso b) c x.val)
  norm_map' f := (twistIso b).norm_map f.val

theorem axis_z (i j : ℕ) : axis true (basis i j) = basis (i+1) j := Subtype.ext (twist_mon true i j)
theorem axis_w (i j : ℕ) : axis false (basis i j) = basis i (j+1) := Subtype.ext (twist_mon false i j)

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem by_density (p : H2 → Prop) (closed : IsClosed {x | p x})
    (base : ∀ i j, p (basis i j)) (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (mul : ∀ c : ℂ, ∀ x, p x → p (c • x)) (x : H2) : p x := by
  let V := (fun z : H2 => z.val) '' {z | p z}
  have cl : IsClosed V := (Submodule.isClosed_topologicalClosure spanP).isClosedMap_subtype_val
    _ closed
  have E : (spanP : Set Lsq) ⊆ V := by
    intro y hy
    change y ∈ Submodule.span ℂ _ at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨i,j⟩,rfl⟩ := hy
      exact ⟨basis i j,base i j,rfl⟩
    | zero => exact ⟨0,zero,rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨a,ha,rfl⟩ := ha
      obtain ⟨b,hb,rfl⟩ := hb
      exact ⟨a+b,add a b ha hb,rfl⟩
    | smul c a _ ha =>
      obtain ⟨a,ha,rfl⟩ := ha
      exact ⟨c • a,mul _ _ ha,rfl⟩
  obtain ⟨y,hy,h⟩ := closure_minimal E cl (show x.val ∈ closure (spanP : Set Lsq) from x.property)
  exact (show y = x from Subtype.ext h) ▸ (show p y from hy)

theorem agree (A B : Iso H2) (h : ∀ i j, A (basis i j) = B (basis i j)) :
    A = B := by
  ext x : 1
  exact by_density (fun y => A y = B y) (isClosed_eq A.continuous B.continuous) h
    (by simp) (by intro a b ha hb; rw [map_add,map_add,ha,hb])
    (by intro c a ha; rw [map_smul,map_smul,ha]) x

theorem commute : Commute (axis true) (axis false) := by
  apply agree
  intro i j
  change axis true (axis false (basis i j)) = axis false (axis true (basis i j))
  rw [axis_w,axis_z,axis_z,axis_w]

theorem vanish (x : H2) (T : Iso H2)
    (h : ∀ i j, ⟪x,T (basis i j)⟫_ℂ = 0) (y : H2) : ⟪x,T y⟫_ℂ = 0 := by
  exact by_density (fun z => ⟪x,T z⟫_ℂ = 0)
    (isClosed_eq (continuous_const.inner T.continuous) continuous_const) h (by simp)
    (by intro a b ha hb; rw [map_add,inner_add_right,ha,hb,add_zero])
    (by intro c a ha; rw [map_smul,inner_smul_right,ha,mul_zero]) y

theorem first_z (j : ℕ) (y : H2) : ⟪basis 0 j,axis true y⟫_ℂ = 0 :=
  vanish _ _ (by intro i k; rw [axis_z]; exact basis_orth (Or.inl (by omega))) y
theorem first_w (i : ℕ) (y : H2) : ⟪basis i 0,axis false y⟫_ℂ = 0 :=
  vanish _ _ (by intro j k; rw [axis_w]; exact basis_orth (Or.inr (by omega))) y

theorem mon_z (m i j : ℕ) : (axis true ^ m) (basis i j) = basis (i+m) j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    change axis true ((axis true ^ m) (basis i j)) = _
    rw [ih,axis_z,Nat.add_assoc]
theorem mon_w (m i j : ℕ) : (axis false ^ m) (basis i j) = basis i (j+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    change axis false ((axis false ^ m) (basis i j)) = _
    rw [ih,axis_w,Nat.add_assoc]

theorem separate_z : Separate (axis true) (axis false) := by
  intro m x hx
  apply vanish
  intro i j
  rw [mon_z]
  cases j with
  | zero => exact inner_eq_zero_symm.mp (first_w _ _)
  | succ j =>
    rw [← axis_w,(axis false).inner_map_map,← mon_z]
    exact hx _

theorem separate_w : Separate (axis false) (axis true) := by
  intro m x hx
  apply vanish
  intro i j
  rw [mon_w]
  cases i with
  | zero => exact inner_eq_zero_symm.mp (first_z _ _)
  | succ i =>
    rw [← axis_z,(axis true).inner_map_map,← mon_w]
    exact hx _

theorem actual_axes : Axes (axis true) (axis false) (basis 0 0) := by
  refine ⟨commute,separate_z,separate_w,?_,first_z 0,first_w 0⟩
  change ‖mon 0 0‖ = 1
  exact orthonormal_mFourier.1 _

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

structure Reads {X : Type} (L : Filter X) (z : Bool → X → ℂ) (e : H2 → X → ℂ) : Prop where
  bound : ∀ b x, ‖z b x‖ ≤ 1
  unit : ∀ᶠ x in L, e (basis 0 0) x = 1
  zero : ∀ᶠ x in L, e 0 x = 0
  add : ∀ f g, ∀ᶠ x in L, e (f+g) x = e f x + e g x
  sub : ∀ f g, ∀ᶠ x in L, e (f-g) x = e f x - e g x
  scale : ∀ (c : ℂ) f, ∀ᶠ x in L, e (c • f) x = c * e f x
  shift : ∀ b f, ∀ᶠ x in L, e (axis b f) x = z b x * e f x

def onT (f : H2) (x : Pair) : ℂ := f.val x
theorem torus_reads : Reads (ae volume) rot onT where
  bound _ _ := (phase_norm _).le
  unit := (mon_ae 0 0).mono (by intro x h; simpa using h)
  zero := Lp.coeFn_zero _ _ _
  add f g := Lp.coeFn_add f.val g.val
  sub f g := Lp.coeFn_sub f.val g.val
  scale c f := Lp.coeFn_smul c f.val
  shift b f := twist_ae b f.val

variable {X : Type} {L : Filter X} {z : Bool → X → ℂ} {e : H2 → X → ℂ}
    (h : Reads L z e)
include h
theorem Reads.sum {ι : Type} (I : Finset ι) (f : ι → H2) :
    ∀ᶠ x in L, e (∑ i ∈ I, f i) x = ∑ i ∈ I, e (f i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using h.zero
  | @insert i I hi ih =>
    filter_upwards [ih,h.add (f i) (∑ j ∈ I, f j)] with x he ha
    rw [sum_insert hi,sum_insert hi,ha,he]

omit h in
theorem Reads.power (A : Iso H2) (a : X → ℂ)
    (ha : ∀ f, ∀ᶠ x in L, e (A f) x = a x * e f x) (m : ℕ) (f : H2) :
    ∀ᶠ x in L, e ((A^m) f) x = a x ^ m * e f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    filter_upwards [ih,ha ((A^m) f)] with x hi he
    rw [pow_succ',pow_succ']
    change e (A ((A^m) f)) x = _
    rw [he,hi,mul_assoc]

theorem Reads.mono (i j : ℕ) :
    ∀ᶠ x in L, e (basis i j) x = z true x ^ i * z false x ^ j := by
  filter_upwards [Reads.power _ _ (h.shift true) i (basis 0 j),
    Reads.power _ _ (h.shift false) j (basis 0 0),h.unit] with x hi hj he
  rw [mon_z,zero_add] at hi
  rw [mon_w,zero_add,he,mul_one] at hj
  rw [hi,hj]

variable {n : ℕ} (hn : 0 < n)
theorem Reads.factor_value (b : Bool) (d : ℕ) (f : H2) :
    ∀ᶠ x in L, e (factor (axis b) hn d f) x = mob (radius n) (z b x ^ d) * e f x := by
  let g := factor (axis b) hn d f
  let r : ℂ := radius n
  filter_upwards [h.sub g (r • f),h.sub f (r • g),h.scale r f,h.scale r g,
    Reads.power _ _ (h.shift b) d (f-r • g)] with x h₁ h₂ h₃ h₄ h₅
  have E : e (g - r • f) x = e ((axis b ^ d) (f-r • g)) x :=
    congrArg (fun y => e y x) (factor_formula (axis b) hn d f)
  rw [h₁,h₅,h₂,h₃,h₄] at E
  have ne := den_ne (radius_pos n).le (radius_lt hn)
    (show ‖z b x ^ d‖ ≤ 1 by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h.bound b x))
  change e g x = ((r+z b x ^ d)/(1+r*z b x ^ d))*e f x
  rw [div_mul_eq_mul_div,eq_div_iff ne]
  linear_combination E

theorem Reads.product_value (b : Bool) (N k : ℕ) (f : H2) :
    ∀ᶠ x in L, e (product (axis b) hn N k f) x = B n N (z b x) k * e f x := by
  induction k with
  | zero => exact h.shift b f
  | succ k ih =>
    filter_upwards [ih,h.factor_value hn b (N^(k+1)) (product (axis b) hn N k f)]
      with x hi hf
    rw [product,B]
    change e (factor _ _ _ (product (axis b) hn N k f)) x = _
    rw [hf,hi,mul_left_comm,mul_assoc]

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {n : ℕ} (hn : 0 < n)
abbrev rect := rectangle (axis true) (axis false) hn
def testVector (N : ℕ) : H2 :=
  ∑ i ∈ range n, (axis true ^ (N^(i+1))) ((axis false ^ (N^(n-i)))
    (rect hn N i (n-1-i) (rect hn N i (n-1-i) (basis 0 0))))
def polynomial (m : ℕ) (c : ℕ → ℕ → ℂ) : H2 :=
  poly (axis true) (axis false) (basis 0 0) (range m) (range m) c
def series (m : ℕ) (c : ℕ → ℕ → ℂ) (z w : ℂ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, c i j * (z^i*w^j)
theorem polynomial_eq (m : ℕ) (c : ℕ → ℕ → ℂ) :
    polynomial m c = ∑ i ∈ range m, ∑ j ∈ range m, c i j • basis i j := by
  simp only [polynomial,poly,plane,mon_w,mon_z,zero_add]

variable {X : Type} {L : Filter X} {z : Bool → X → ℂ} {e : H2 → X → ℂ}
    (h : Reads L z e)
include h
theorem Reads.rect (N i j : ℕ) (f : H2) :
    ∀ᶠ x in L, e (Analytic.rect hn N i j f) x =
      K n (B n N (z true x) i) (B n N (z false x) j) * e f x := by
  let A := product (axis true) hn N i
  let D := product (axis false) hn N j
  have E (k : ℕ) : ∀ᶠ x in L, e (atom A D n k f) x =
      (B n N (z true x) i)^k * (B n N (z false x) j)^(n-1-k) * e f x := by
    filter_upwards [Reads.power _ _ (h.product_value hn true N i) k ((D^(n-1-k)) f),
      Reads.power _ _ (h.product_value hn false N j) (n-1-k) f] with x h₁ h₂
    change e ((A^k) ((D^(n-1-k)) f)) x = _
    rw [h₁,h₂,mul_assoc]
  filter_upwards [h.scale (n:ℂ)⁻¹ (∑ k ∈ range n, atom A D n k f),
    h.sum (range n) (fun k => atom A D n k f),
    (eventually_all_finset (range n)).mpr (fun k _ => E k)] with x hs hu ha
  rw [Analytic.rect,rectangle,kernel,LinearMap.smul_apply,LinearMap.sum_apply]
  change e ((n:ℂ)⁻¹ • ∑ k ∈ range n, atom A D n k f) x = _
  rw [hs,hu,K,mul_assoc,sum_mul,sum_congr rfl ha]

theorem Reads.test (N : ℕ) :
    ∀ᶠ x in L, e (testVector hn N) x = F n N (z true x) (z false x) := by
  let V (i : ℕ) := Analytic.rect hn N i (n-1-i)
  let Y (i : ℕ) := V i (V i (basis 0 0))
  let G (i : ℕ) := (axis true ^ (N^(i+1))) ((axis false ^ (N^(n-i))) (Y i))
  have E (i : ℕ) : ∀ᶠ x in L, e (G i) x =
      (z true x)^(N^(i+1)) * (z false x)^(N^(n-i)) *
        K n (B n N (z true x) i) (B n N (z false x) (n-1-i)) ^ 2 := by
    filter_upwards [Reads.power _ _ (h.shift true) (N^(i+1)) ((axis false ^ (N^(n-i))) (Y i)),
      Reads.power _ _ (h.shift false) (N^(n-i)) (Y i),h.rect hn N i (n-1-i) (V i (basis 0 0)),
      h.rect hn N i (n-1-i) (basis 0 0),h.unit] with x h₁ h₂ h₃ h₄ h₅
    unfold G
    rw [h₁,h₂]
    unfold Y V
    rw [h₃,h₄,h₅,mul_one,sq,mul_assoc]
  filter_upwards [h.sum (range n) G,(eventually_all_finset (range n)).mpr
    (fun i _ => E i)] with x he ha
  exact he.trans (sum_congr rfl ha)

theorem Reads.poly (m : ℕ) (c : ℕ → ℕ → ℂ) :
    ∀ᶠ x in L, e (polynomial m c) x = series m c (z true x) (z false x) := by
  have E (i : ℕ) : ∀ᶠ x in L, e (∑ j ∈ range m, c i j • basis i j) x =
      ∑ j ∈ range m, c i j * (z true x^i*z false x^j) := by
    filter_upwards [h.sum (range m) (fun j => c i j • basis i j),
      (eventually_all_finset (range m)).mpr (fun j _ =>
        (h.scale (c i j) (basis i j)).and (h.mono i j))] with x he ha
    rw [he]
    exact sum_congr rfl (fun j hj => by rw [(ha j hj).1,(ha j hj).2])
  filter_upwards [h.sum (range m) (fun i => ∑ j ∈ range m, c i j • basis i j),
    (eventually_all_finset (range m)).mpr (fun i _ => E i)] with x he ha
  rw [polynomial_eq]
  exact he.trans (sum_congr rfl ha)
end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

abbrev Lone := Lp ℂ 1 (volume : Measure Pair)
def forget (f : H2) : Lone :=
  ((Lp.memLp f.val).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)).toLp _
theorem forget_ae (f : H2) : ∀ᵐ x, forget f x = onT f x :=
  MemLp.coeFn_toLp _
def forgetL : H2 →ₗ[ℂ] Lone where
  toFun := forget
  map_add' f g := by
    apply Lp.ext
    filter_upwards [forget_ae (f+g),forget_ae f,forget_ae g,torus_reads.add f g,
      Lp.coeFn_add (forget f) (forget g)] with x he hf hg ha hl
    simp only [he,hl,ha,Pi.add_apply,hf,hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [forget_ae (c • f),forget_ae f,torus_reads.scale c f,
      Lp.coeFn_smul c (forget f)] with x he hf hs hl
    simp only [he,hl,hs,Pi.smul_apply,hf,smul_eq_mul,RingHom.id_apply]

def incl : H2 →L[ℂ] Lone := forgetL.mkContinuous 1 (by
  intro f
  rw [one_mul]
  change ‖forget f‖ ≤ ‖f.val‖
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (forget_ae f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_le_eLpNorm_of_exponent_le
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp f.val).1))

def H1sub : Submodule ℂ Lone := (LinearMap.range forgetL).topologicalClosure
abbrev H1 := ↥H1sub
instance fullH1 : CompleteSpace H1 :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
def inject (f : H2) : H1 := ⟨forget f,Submodule.le_topologicalClosure _ (LinearMap.mem_range_self forgetL f)⟩

theorem norm_test {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ‖inject (testVector hn N)‖ = ∫ x, ‖traceF n N x‖ := by
  change ‖forget (testVector hn N)‖ = _
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [forget_ae (testVector hn N),torus_reads.test hn N] with x he ht
  rw [he,ht]
  rfl

def pairingL (g : C(Pair,ℂ)) : Lone →ₗ[ℂ] ℂ where
  toFun f := ∫ x, g x * f x
  map_add' f h := by
    have I (u : Lone) : Integrable (fun x => g x * u x) :=
      (L1.integrable_coeFn u).bdd_mul g.continuous.aestronglyMeasurable ⟨‖g‖,g.norm_coe_le_norm⟩
    rw [← integral_add (I f) (I h)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f h] with x e
    rw [e,Pi.add_apply,mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with x e
    rw [e,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem pairing_bound (g : C(Pair,ℂ)) (f : Lone) : ‖pairingL g f‖ ≤ ‖g‖ * ‖f‖ := by
  have I : Integrable (fun x => g x * f x) :=
    (L1.integrable_coeFn f).bdd_mul g.continuous.aestronglyMeasurable ⟨‖g‖,g.norm_coe_le_norm⟩
  apply (norm_integral_le_integral_norm (fun x => g x * f x)).trans
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  apply integral_mono I.norm ((L1.integrable_coeFn f).norm.const_mul _)
  intro x
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _)

def pairingC (g : C(Pair,ℂ)) : Lone →L[ℂ] ℂ :=
  (pairingL g).mkContinuous ‖g‖ (pairing_bound g)

theorem pairing_cont (f : Lone) : Continuous (fun g : C(Pair,ℂ) => pairingC g f) := by
  have H (g h : C(Pair,ℂ)) : pairingC g f - pairingC h f = pairingL (g-h) f := by
    have I (u : C(Pair,ℂ)) : Integrable (fun x => u x * f x) :=
      (L1.integrable_coeFn f).bdd_mul u.continuous.aestronglyMeasurable ⟨‖u‖,u.norm_coe_le_norm⟩
    change (∫ x, g x * f x) - (∫ x, h x * f x) = ∫ x, (g-h) x * f x
    rw [← integral_sub (I g) (I h)]
    simp only [ContinuousMap.sub_apply,sub_mul]
  apply LipschitzWith.continuous (K := ‖f‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro g h
  rw [dist_eq_norm,H,dist_eq_norm,mul_comm]
  exact pairing_bound _ _

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def pointCoord (b : Bool) (p : Bidisk) : ℂ := if b then p.val.1 else p.val.2
theorem point_lt (b : Bool) (p : Bidisk) : ‖pointCoord b p‖ < 1 := by
  cases b
  · exact p.property.2
  · exact p.property.1

def cauchy (a : ℂ) (t : UnitAddCircle) := (1-a*conj (phase t))⁻¹
theorem cauchy_ne {a : ℂ} (ha : ‖a‖ < 1) (t : UnitAddCircle) :
    1-a*conj (phase t) ≠ 0 :=
  norm_pos_iff.mp (one_sub_pos (by simpa [norm_mul] using ha))

theorem cauchy_cont {a : ℂ} (ha : ‖a‖ < 1) : Continuous (cauchy a) :=
  (continuous_const.sub (continuous_const.mul (continuous_star.comp phase_cont))).inv₀ (cauchy_ne ha)

theorem cauchy_mass {a : ℂ} (ha : ‖a‖ < 1) : (∫ t, cauchy a t) = 1 := by
  have H := mean_value (fun z => (1-conj a*z)⁻¹) (by
    apply DifferentiableOn.inv (by fun_prop)
    intro z hz
    refine norm_pos_iff.mp (one_sub_pos ?_)
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (disc_norm hz)).trans_lt ha)
  have E := congrArg (starRingEnd ℂ) H
  rw [← integral_conj] at E
  simpa [cauchy] using E

theorem cauchy_power {a : ℂ} (ha : ‖a‖ < 1) (m : ℕ) :
    (∫ t, cauchy a t * phase t^m) = a^m := by
  induction m with
  | zero => simp [cauchy_mass ha]
  | succ m ih =>
    have H (t : UnitAddCircle) : cauchy a t * phase t^(m+1) =
        phase t^(m+1) + a * (cauchy a t * phase t^m) := by
      have E : conj (phase t) * phase t = 1 := by
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one]
      have J : cauchy a t * (1-a*conj (phase t)) = 1 := inv_mul_cancel₀ (cauchy_ne ha t)
      rw [pow_succ]
      linear_combination phase t^m * phase t * J + a * cauchy a t * phase t^m * E
    simp_rw [H]
    rw [integral_add (int_cont (phase_cont.pow _))
      (int_cont (continuous_const.mul ((cauchy_cont ha).mul (phase_cont.pow m)))),
      integral_const_mul,ih,phase_mean _ (by omega),zero_add,pow_succ']

def kernels : C(Bidisk × Pair,ℂ) where
  toFun p := cauchy p.1.val.1 (p.2 true) * cauchy p.1.val.2 (p.2 false)
  continuous_toFun := by
    apply Continuous.mul
    · apply Continuous.inv₀ (by apply Continuous.sub continuous_const; apply Continuous.mul (by fun_prop); exact continuous_star.comp (by fun_prop))
      exact fun p => cauchy_ne p.1.property.1 _
    · apply Continuous.inv₀ (by apply Continuous.sub continuous_const; apply Continuous.mul (by fun_prop); exact continuous_star.comp (by fun_prop))
      exact fun p => cauchy_ne p.1.property.2 _

def evalOne (p : Bidisk) : H1 →L[ℝ] ℂ :=
  ((pairingC (kernels.curry p)).comp H1sub.subtypeL).restrictScalars ℝ
def functional (p : Bidisk) : H2 →L[ℂ] ℂ := (pairingC (kernels.curry p)).comp incl
def evalTwo (f : H2) (p : Bidisk) := functional p f

theorem continuous_one (f : H1) : Continuous (fun p => evalOne p f) :=
  (pairing_cont f.val).comp kernels.curry.continuous
theorem continuous_two (f : H2) : Continuous (evalTwo f) :=
  (pairing_cont (forget f)).comp kernels.curry.continuous

theorem eval_basis (i j : ℕ) (p : Bidisk) : evalTwo (basis i j) p = p.val.1^i * p.val.2^j := by
  let g (b : Bool) (t : UnitAddCircle) :=
    cauchy (pointCoord b p) t * phase t ^ (if b then i else j)
  have H := integral_fintype_prod_eq_prod Bool (E := fun _ => UnitAddCircle) g
  have G (b : Bool) : (∫ t, g b t) = pointCoord b p ^ (if b then i else j) :=
    cauchy_power (point_lt b p) _
  simp only [G,Fintype.prod_bool,Bool.false_eq_true,if_false,if_true] at H
  refine Eq.trans ?_ H
  change (∫ x, kernels (p,x) * forget (basis i j) x) = _
  apply integral_congr_ae
  filter_upwards [forget_ae (basis i j),torus_reads.mono i j] with x he hm
  rw [he,hm]
  simp only [kernels,ContinuousMap.coe_mk,g,pointCoord,rot,Bool.false_eq_true,if_false,if_true]
  ring

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem eval_shift (b : Bool) (x : H2) (p : Bidisk) :
    evalTwo (axis b x) p = pointCoord b p * evalTwo x p := by
  change functional p (axis b x) = pointCoord b p * functional p x
  apply by_density (fun y => functional p (axis b y) = pointCoord b p * functional p y)
    (isClosed_eq ((functional p).continuous.comp (axis b).continuous)
      (continuous_const.mul (functional p).continuous)) _ _ _ _ x
  · intro i j
    change evalTwo (axis b (basis i j)) p = pointCoord b p * evalTwo (basis i j) p
    cases b
    · rw [axis_w,eval_basis,eval_basis,pow_succ]; simp [pointCoord]; ring
    · rw [axis_z,eval_basis,eval_basis,pow_succ]; simp [pointCoord]; ring
  · simp
  · intro a b ha hb
    rw [map_add,map_add,map_add,ha,hb,mul_add]
  · intro c a ha
    rw [map_smul,map_smul,map_smul,ha,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem disk_reads : Reads ⊤ pointCoord evalTwo where
  bound b p := (point_lt b p).le
  unit := Eventually.of_forall (fun p => by simp [eval_basis])
  zero := Eventually.of_forall (fun p => map_zero (functional p))
  add f g := Eventually.of_forall (fun p => map_add (functional p) f g)
  sub f g := Eventually.of_forall (fun p => map_sub (functional p) f g)
  scale c f := Eventually.of_forall (fun p => map_smul (functional p) c f)
  shift b f := Eventually.of_forall (eval_shift b f)

theorem true_test {n : ℕ} (hn : 0 < n) (N : ℕ) (p : Bidisk) :
    evalOne p (inject (testVector hn N)) = testFun n N p :=
  eventually_top.mp (disk_reads.test hn N) p

theorem norm_sq_T (x : H2) : ‖x‖^2 = ∫ t, ‖onT x t‖^2 := by
  apply Complex.ofReal_injective
  change ((‖x.val‖^2:ℝ):ℂ) = _
  erw [Complex.ofReal_pow,← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x.val,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (onT x t)

theorem decay_eq (N i a : ℕ) : decay N i a = rho N i ^ a := by
  rw [decay,rho,← Real.exp_nat_mul]
  congr 1
  ring

theorem boundary_poly {n N : ℕ} (hN : 0 < N) (i m : ℕ) (c : ℕ → ℕ → ℂ) :
    ∀ᵐ x, onT (polynomial m (dilate N (i+1) (n-i) c)) x =
      evalTwo (polynomial m c) (atRadius n hN i x) := by
  filter_upwards [torus_reads.poly m (dilate N (i+1) (n-i) c)] with x he
  rw [he,eventually_top.mp (disk_reads.poly m c)]
  unfold series
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [pointCoord,atRadius,point,rot,dilate,decay_eq,if_true,Bool.false_eq_true,if_false,
    mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem kernel_integral {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (i m : ℕ) (c : ℕ → ℕ → ℂ) :
    (∫ x, weight n N i x * ‖evalTwo (polynomial m c) (atRadius n hN i x)‖^2) =
    ‖rect hn N i (n-1-i) (polynomial m (dilate N (i+1) (n-i) c))‖^2 := by
  rw [norm_sq_T]
  apply integral_congr_ae
  filter_upwards [torus_reads.rect hn N i (n-1-i) (polynomial m (dilate N (i+1) (n-i) c)),
    boundary_poly (n := n) hN i m c] with x he hp
  rw [he,hp,norm_mul,mul_pow]
  rfl

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def finitePoly : Submodule ℂ H2 where
  carrier := {x | ∀ᶠ m : ℕ in atTop, ∃ c, x = polynomial m c}
  zero_mem' := by
    exact Eventually.of_forall fun m => ⟨fun _ _ => 0,by simp [polynomial_eq]⟩
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy] with m h₁ h₂
    obtain ⟨a,rfl⟩ := h₁
    obtain ⟨b,rfl⟩ := h₂
    exact ⟨fun i j => a i j + b i j,by simp [polynomial_eq,add_smul,sum_add_distrib]⟩
  smul_mem' := by
    intro c x hx
    filter_upwards [hx] with m h
    obtain ⟨a,rfl⟩ := h
    exact ⟨fun i j => c * a i j,by simp [polynomial_eq,mul_smul,smul_sum]⟩

theorem finite_basis (i j : ℕ) : basis i j ∈ finitePoly := by
  change ∀ᶠ m : ℕ in atTop, ∃ c, basis i j = polynomial m c
  filter_upwards [eventually_gt_atTop i,eventually_gt_atTop j] with m hi hj
  refine ⟨fun k l => if i = k then (if j = l then 1 else 0) else 0,?_⟩
  rw [polynomial_eq,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
  · intro k _ hk; simp [Ne.symm hk]

theorem finite_dense (x : H2) : x ∈ closure (finitePoly : Set H2) := by
  let V := finitePoly.topologicalClosure
  exact by_density (fun y => y ∈ V) (Submodule.isClosed_topologicalClosure _)
    (fun i j => Submodule.le_topologicalClosure _ (finite_basis i j))
    V.zero_mem (fun _ _ => V.add_mem) (fun c _ => V.smul_mem c) x

theorem extend_square (μ : Measure Bidisk) (C : ℝ)
    (h : ∀ f ∈ finitePoly, eLpNorm (evalTwo f) 2 μ ≤ ENNReal.ofReal (C * ‖f‖)) (x : H2) :
    eLpNorm (evalTwo x) 2 μ ≤ ENNReal.ofReal (C * ‖x‖) := by
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (finite_dense x)
  have he := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := μ) (p := 2)
    (fun k => (continuous_two (u k)).aestronglyMeasurable) (evalTwo x)
    (ae_of_all μ (fun p => ((functional p).continuous.tendsto x).comp lim))
  have ht : Tendsto (fun k => ENNReal.ofReal (C * ‖u k‖)) atTop
      (𝓝 (ENNReal.ofReal (C * ‖x‖))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (lim.norm.const_mul C)
  exact he.trans ((liminf_le_liminf (Eventually.of_forall (fun k => h _ (hu k)))).trans_eq ht.liminf_eq)

theorem embedding {n : ℕ} (hn : 0 < n) :
    ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N, ∀ f : H2,
      eLpNorm (evalTwo f) 2 (modelMeasure n hN) ≤ ENNReal.ofReal (Real.sqrt 5532 * ‖f‖) := by
  filter_upwards [dilated_square (axis true) (axis false) (basis 0 0) hn actual_axes] with N H
  intro hN
  apply extend_square
  intro f hf
  change ∀ᶠ m : ℕ in atTop, ∃ c, f = polynomial m c at hf
  obtain ⟨m,⟨c,rfl⟩,hm⟩ := (hf.and (eventually_ge_atTop (N^n))).exists
  have E : ‖polynomial m c‖^2 = mass m c := poly_norm _ _ _ actual_axes _ _ _
  suffices hh : eLpNorm (evalTwo (polynomial m c)) 2 (modelMeasure n hN) ^ 2 ≤
      ENNReal.ofReal (Real.sqrt 5532 * ‖polynomial m c‖) ^ 2 from
    le_of_not_gt fun h => not_lt_of_ge hh (ENNReal.pow_lt_pow_left h (by norm_num))
  rw [model_square hn hN _ (continuous_two _),← ENNReal.ofReal_pow (by positivity),
    mul_pow,Real.sq_sqrt (by norm_num),E]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [kernel_integral hn hN]
  exact H m hm c

end Bidisc.Analytic
end

/-! The Hardy spaces are the norm closures of analytic polynomials on the
distinguished boundary with normalized Haar measure. Interior values are
the two-variable Cauchy integrals. The final statements have no hypotheses. -/
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- The closure of H² in L¹ is exactly the L¹ closure of the analytic monomials. -/
theorem H1_description :
    H1sub = (Submodule.span ℂ (Set.range (fun p : ℕ × ℕ =>
      forget (basis p.1 p.2)))).topologicalClosure := by
  let V := (Submodule.span ℂ (Set.range (fun p : ℕ × ℕ =>
    forget (basis p.1 p.2)))).topologicalClosure
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨x,rfl⟩
      let S := V.comap forgetL
      exact by_density (fun y => y ∈ S)
        ((Submodule.isClosed_topologicalClosure _).preimage incl.continuous)
        (fun i j => Submodule.le_topologicalClosure _
          (Submodule.subset_span (Set.mem_range.mpr ⟨(i,j),rfl⟩) :
            forget (basis i j) ∈ Submodule.span ℂ (Set.range (fun p : ℕ × ℕ =>
              forget (basis p.1 p.2)))))
        S.zero_mem (fun _ _ => S.add_mem) (fun c _ => S.smul_mem c) x
    · exact Submodule.isClosed_topologicalClosure _
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      exact (inject (basis p.1 p.2)).property
    · exact Submodule.isClosed_topologicalClosure _

def Model (μ : Measure Bidisk) : Prop :=
  ∃ (n N : ℕ) (hN : 0 < N), 0 < n ∧ μ = modelMeasure n hN

def Mixture (ν : Measure Bidisk) : Prop :=
  ∃ μ : ℕ → Measure Bidisk, ν = mix μ ∧ ∀ k, Model (μ k) ∧
    ∀ g : H2, eLpNorm (evalTwo g) 2 (μ k) ≤ ENNReal.ofReal (Real.sqrt 5532 * ‖g‖)

theorem constructed :
    ∃ (ν : Measure Bidisk) (f : H1), IsProbabilityMeasure ν ∧
      (∀ g : H2, eLpNorm (evalTwo g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * ‖g‖)) ∧
      ¬ Integrable (fun p => evalOne p f) ν ∧
      ¬ WeakProduct evalTwo (fun p => evalOne p f) ∧ Mixture ν := by
  apply separation Model evalOne evalTwo (fun f => (continuous_one f).measurable)
    (fun g => (continuous_two g).measurable) _ (min height (1/4))
    (lt_min height_pos (by norm_num))
  intro ε he
  obtain ⟨n,h,hn⟩ := ((finite_tests he).and (eventually_gt_atTop 0)).exists
  obtain ⟨N,⟨hN,hp,hs,_,hm⟩,hb⟩ := (h.and (embedding hn)).exists
  refine ⟨modelMeasure n hN,inject (testVector hn N),largeSet n N,hp,hb hN,?_,
    large_meas hn N,?_,?_,n,N,hN,hn,rfl⟩
  · rwa [norm_test]
  · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hm
  · intro p h₁
    rw [true_test]
    exact (min_le_left _ _).trans h₁

/-- A single probability measure separates the H² and H¹ embeddings. -/
theorem counterexample :
    ∃ (ν : Measure Bidisk) (f : H1), IsProbabilityMeasure ν ∧
      (∀ g : H2, eLpNorm (evalTwo g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * ‖g‖)) ∧
      ¬ Integrable (fun p => evalOne p f) ν ∧
      ¬ WeakProduct evalTwo (fun p => evalOne p f) := by
  obtain ⟨ν,f,hp,hb,hf,hw,_⟩ := constructed
  exact ⟨ν,f,hp,hb,hf,hw⟩

/-- No absolutely norm-summable product series represents this Hardy function,
even if only pointwise convergence throughout the bidisc is required. -/
theorem weak_factorization_fails :
    ∃ f : H1, ¬ ∃ g h : ℕ → H2, Summable (fun k => ‖g k‖ * ‖h k‖) ∧
      ∀ p : Bidisk, Tendsto (fun m => ∑ k ∈ range m, evalTwo (g k) p * evalTwo (h k) p)
        atTop (𝓝 (evalOne p f)) := by
  obtain ⟨_,f,_,_,_,hf⟩ := counterexample
  exact ⟨f,hf⟩

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

abbrev domain : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
abbrev Hol (g : ℂ × ℂ → ℂ) := DifferentiableOn ℂ g domain
def denom (b : Bool) (a : ℂ) : C(Pair,ℂ) :=
  1 - a • (⟨fun t => conj (phase (t b)), continuous_star.comp (phase_cont.comp (continuous_apply b))⟩ : C(Pair,ℂ))

theorem denom_unit (b : Bool) {a : ℂ} (ha : ‖a‖ < 1) : IsUnit (denom b a) := by
  refine isUnit_of_mul_eq_one _ (⟨fun t => cauchy a (t b), (cauchy_cont ha).comp (continuous_apply b)⟩ : C(Pair,ℂ)) ?_
  ext t
  exact mul_inv_cancel₀ (cauchy_ne ha (t b))

theorem inverse_apply (b : Bool) {a : ℂ} (ha : ‖a‖ < 1) (t : Pair) :
    Ring.inverse (denom b a) t = cauchy a (t b) := by
  exact inv_eq_of_mul_eq_one_right (show (1-a*conj (phase (t b))) * Ring.inverse (denom b a) t = 1 from
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (denom_unit b ha)) t) |>.symm

def testLinear (f : H1) : C(Pair,ℂ) →L[ℂ] ℂ where
  toFun g := pairingC g f.val
  map_add' g h := by
    have I (u : C(Pair,ℂ)) : Integrable (fun x => u x * f.val x) :=
      (L1.integrable_coeFn f.val).bdd_mul u.continuous.aestronglyMeasurable ⟨‖u‖,u.norm_coe_le_norm⟩
    change (∫ x, (g x+h x)*f.val x) = (∫ x, g x*f.val x) + ∫ x, h x*f.val x
    simp_rw [add_mul]
    exact integral_add (I g) (I h)
  map_smul' c g := by
    change (∫ x, (c*g x)*f.val x) = c * ∫ x, g x*f.val x
    simp_rw [mul_assoc,integral_const_mul]
  cont := pairing_cont _

def extension (f : H1) (p : ℂ × ℂ) :=
  testLinear f (Ring.inverse (denom true p.1) * Ring.inverse (denom false p.2))

theorem hol_extension (f : H1) : Hol (extension f) := by
  have H (b : Bool) : Differentiable ℂ (denom b) := by unfold denom; fun_prop
  intro p hp
  exact (testLinear f).differentiable.differentiableAt.comp p
    ((((H true).differentiableAt.comp p differentiableAt_fst).inverse (denom_unit true hp.1)).mul
    (((H false).differentiableAt.comp p differentiableAt_snd).inverse (denom_unit false hp.2))) |>.differentiableWithinAt

theorem extension_eq (f : H1) (p : Bidisk) : extension f p.val = evalOne p f := by
  have e : Ring.inverse (denom true p.val.1) * Ring.inverse (denom false p.val.2) = kernels.curry p := by
    ext x
    rw [ContinuousMap.mul_apply,inverse_apply _ p.property.1,inverse_apply _ p.property.2]
    rfl
  rw [extension,e]
  rfl

def slice (g : ℂ × ℂ → ℂ) (r : ℝ) (x : Pair) := g (r * phase (x true),r * phase (x false))
theorem slice_cont {g : ℂ × ℂ → ℂ} (hg : Hol g) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Continuous (slice g r) :=
  hg.continuousOn.comp_continuous (f := fun x : Pair => ((r:ℂ)*phase (x true),(r:ℂ)*phase (x false)))
    (by fun_prop) (fun x => ⟨scaled_lt hr.1.le hr.2 (phase_norm _).le,scaled_lt hr.1.le hr.2 (phase_norm _).le⟩)

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem reproduce (f : ℂ → ℂ) (h : DifferentiableOn ℂ f disc)
    {a : ℂ} (ha : ‖a‖ < 1) : (∫ t, cauchy a t * f (phase t)) = f a := by
  have H := h.circleIntegral_sub_inv_smul (w := a) (by simpa [Metric.mem_ball] using ha)
  let F (z : ℂ) := (1-a*conj z)⁻¹ * f z
  have aux (θ : ℝ) : deriv (circleMap 0 1) θ •
      ((circleMap 0 1 θ - a)⁻¹ • f (circleMap 0 1 θ)) =
      Complex.I * F (circleMap 0 1 θ) := by
    have h1 : ‖circleMap 0 1 θ‖ = 1 := by simp
    have e : circleMap 0 1 θ * conj (circleMap 0 1 θ) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h1,one_pow,Complex.ofReal_one]
    have ne : circleMap 0 1 θ ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; norm_num)
    have eq : circleMap 0 1 θ - a = circleMap 0 1 θ * (1-a*conj (circleMap 0 1 θ)) := by
      linear_combination a * e
    rw [deriv_circleMap,smul_eq_mul,smul_eq_mul,eq,mul_inv]
    unfold F
    rw [mul_comm _ Complex.I, mul_assoc, mul_assoc (circleMap 0 1 θ)⁻¹, mul_inv_cancel_left₀ ne]
  unfold circleIntegral at H
  simp_rw [aux] at H
  rw [intervalIntegral.integral_const_mul,smul_eq_mul,mul_comm _ Complex.I,mul_assoc] at H
  have H' := mul_left_cancel₀ Complex.I_ne_zero H
  have J := fourierCoeff_eq_intervalIntegral (fun x => F (phase x)) 0 0
  simp only [fourierCoeff,neg_zero,fourier_zero,one_smul,div_one,zero_add,phase_real] at J
  rw [intervalIntegral.integral_comp_mul_left (fun t => F (circleMap 0 1 t))
      (Real.two_pi_pos.ne'),mul_zero,mul_one,H'] at J
  change (∫ t, F (phase t) ∂haarAddCircle) = f a
  rw [J,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,
    ← mul_assoc,inv_mul_cancel₀ (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')),one_mul]

def axes (t u : UnitAddCircle) : Pair := fun b => if b then t else u
@[fun_prop] theorem axes_cont : Continuous (fun p : UnitAddCircle × UnitAddCircle => axes p.1 p.2) := by
  apply continuous_pi
  intro b
  cases b <;> simp [axes] <;> fun_prop

theorem split_torus (f : Pair → ℂ) (hf : Continuous f) :
    (∫ x, f x) = ∫ t, ∫ u, f (axes t u) := by
  let G (p : UnitAddCircle × UnitAddCircle) (x : Pair) := f (axes p.1 p.2 + x)
  have hc : Continuous (Function.uncurry G) :=
    hf.comp ((axes_cont.comp continuous_fst).add continuous_snd)
  have ea (p : UnitAddCircle × UnitAddCircle) : (∫ x, G p x) = ∫ x, f x :=
    integral_add_left_eq_self f (axes p.1 p.2)
  have eb (x : Pair) : (∫ p, G p x) = ∫ t, ∫ u, f (axes t u) := by
    have E (p : UnitAddCircle × UnitAddCircle) : G p x = f (axes (x true+p.1) (x false+p.2)) := by
      unfold G
      congr 1
      funext b
      cases b <;> simp [axes,add_comm]
    rw [show (volume : Measure (UnitAddCircle × UnitAddCircle)) = volume.prod volume from rfl,
      integral_prod _ (int_cont (show Continuous (fun p => G p x) from hf.comp (axes_cont.add continuous_const)))]
    simp_rw [E]
    have eu (t : UnitAddCircle) : (∫ u, f (axes (x true+t) (x false+u))) = ∫ u, f (axes (x true+t) u) :=
      integral_add_left_eq_self (fun u => f (axes (x true+t) u)) (x false)
    simp_rw [eu]
    exact integral_add_left_eq_self (fun t => ∫ u, f (axes t u)) (x true)
  have he := integral_integral_swap_of_hasCompactSupport (μ := volume) (ν := volume) (f := G) hc (HasCompactSupport.of_compactSpace _)
  simpa only [ea,eb,integral_const,measureReal_univ_eq_one,one_smul] using he

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {g : ℂ × ℂ → ℂ} {r : ℝ} (hg : Hol g) (hr : r ∈ Set.Ioo (0:ℝ) 1)
include hg hr

theorem left_diff {w : ℂ} (hw : ‖w‖ ≤ 1) :
    DifferentiableOn ℂ (fun z => g (r*z,r*w)) disc :=
  hg.comp (f := fun z => ((r:ℂ)*z,(r:ℂ)*w)) (by fun_prop)
    (fun _ hz => ⟨scaled_lt hr.1.le hr.2 (disc_norm hz),scaled_lt hr.1.le hr.2 hw⟩)

theorem right_diff {z : ℂ} (hz : ‖z‖ ≤ 1) :
    DifferentiableOn ℂ (fun w => g (r*z,r*w)) disc :=
  hg.comp (f := fun w => ((r:ℂ)*z,(r:ℂ)*w)) (by fun_prop)
    (fun _ hw => ⟨scaled_lt hr.1.le hr.2 hz,scaled_lt hr.1.le hr.2 (disc_norm hw)⟩)

theorem slice_formula (p : Bidisk) : (∫ x, kernels (p,x) * slice g r x) =
    g (r*p.val.1,r*p.val.2) := by
  rw [split_torus (fun x => kernels (p,x) * slice g r x) ((kernels.continuous.comp (continuous_const.prodMk continuous_id)).mul (slice_cont hg hr))]
  have E (t : UnitAddCircle) :
      (∫ u, kernels (p,axes t u) * slice g r (axes t u)) =
      cauchy p.val.1 t * g (r * phase t,r*p.val.2) := by
    change (∫ u, cauchy p.val.1 t * cauchy p.val.2 u * g (r * phase t,r*phase u)) = _
    simp_rw [mul_assoc,integral_const_mul]
    rw [reproduce _ (right_diff hg hr (phase_norm t).le) p.property.2]
  simp_rw [E]
  exact reproduce _ (left_diff hg hr p.property.2.le) p.property.1

omit hg hr in
theorem negative {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f disc) {k : ℤ} (hk : k < 0) :
    (∫ t, fourier (-k) t * f (phase t)) = 0 := by
  let j := (-k).toNat
  have he : -k = (j:ℤ) := by unfold j; omega
  have hn : j ≠ 0 := by unfold j; omega
  have E (t : UnitAddCircle) : fourier (-k) t = phase t ^ j := by
    rw [he,fourier_apply,natCast_zsmul]
    exact phase_multiple _ _
  simp_rw [E]
  simpa [zero_pow hn] using mean_value (fun z => z^j*f z) ((differentiableOn_id.pow j).mul hd)

theorem neg_coeff (a : Bool → ℤ) (ha : a true < 0 ∨ a false < 0) :
    mFourierCoeff (slice g r) a = 0 := by
  let F (t u : UnitAddCircle) := fourier (-a true) t * fourier (-a false) u * g (r*phase t,r*phase u)
  have hc : Continuous (fun x => mFourier (-a) x * slice g r x) :=
    (mFourier (-a)).continuous.mul (slice_cont hg hr)
  unfold mFourierCoeff
  simp only [smul_eq_mul]
  rw [split_torus _ hc]
  simp only [mFourier, ContinuousMap.coe_mk,Fintype.prod_bool,Pi.neg_apply]
  change (∫ t, ∫ u, F t u) = _
  rcases ha with h|h
  · have C : Continuous (Function.uncurry F) :=
      (((fourier (-a true)).continuous.comp continuous_fst).mul
       ((fourier (-a false)).continuous.comp continuous_snd)).mul ((slice_cont hg hr).comp axes_cont)
    rw [integral_integral_swap (int_cont C)]
    have E (u : UnitAddCircle) : (∫ t, F t u) = 0 := by
      unfold F
      simp_rw [mul_comm _ (fourier (-a false) u),mul_assoc,integral_const_mul]
      rw [negative (left_diff hg hr (phase_norm u).le) h,mul_zero]
    simp [E]
  · have E (t : UnitAddCircle) : (∫ u, F t u) = 0 := by
      unfold F
      simp_rw [mul_assoc,integral_const_mul]
      rw [negative (right_diff hg hr (phase_norm t).le) h,mul_zero]
    simp [E]

theorem slice_lift : ∃ v : H2, (∀ᵐ x, onT v x = slice g r x) ∧
    ∀ p : Bidisk, evalTwo v p = g (r*p.val.1,r*p.val.2) := by
  let F : C(Pair,ℂ) := ⟨slice g r,slice_cont hg hr⟩
  let v : Lsq := ContinuousMap.toLp 2 volume ℂ F
  have hm : v ∈ H2sub := by
    apply (Submodule.isClosed_topologicalClosure spanP).mem_of_tendsto
      (hasSum_mFourier_series_L2 v)
    apply Eventually.of_forall
    intro I
    apply Submodule.sum_mem
    intro a _
    by_cases h : a true < 0 ∨ a false < 0
    · have h0 : mFourierCoeff v a = 0 := (mFourierCoeff_toLp F a).trans (neg_coeff hg hr a h)
      rw [h0,zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      have e : mFourierLp 2 a = Analytic.mon (a true).toNat (a false).toNat := by
        unfold Analytic.mon
        congr 1
        funext b
        cases b <;> simp <;> omega
      rw [e]
      exact (basis _ _).property
  have ha : ∀ᵐ x, onT ⟨v,hm⟩ x = slice g r x := ContinuousMap.coeFn_toLp volume F
  refine ⟨⟨v,hm⟩,ha,fun p => ?_⟩
  rw [← slice_formula hg hr p]
  change (∫ x, kernels (p,x) * forget ⟨v,hm⟩ x) = _
  apply integral_congr_ae
  filter_upwards [forget_ae ⟨v,hm⟩,ha] with x he hx
  rw [he,hx]

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
include hr

theorem poly_bound (m : ℕ) (c : ℕ → ℕ → ℂ) :
    (∫ x : Pair, ‖series m c (r*phase (x true)) (r*phase (x false))‖) ≤
    ∫ x : Pair, ‖series m c (phase (x true)) (phase (x false))‖ := by
  let P (x : Pair) (a : ℂ) := series m c (a*phase (x true)) (a*phase (x false))
  let G (x : Pair) (t : UnitAddCircle) := P x (mob r (phase t))
  have C : Continuous (Function.uncurry G) := by
    have H : Continuous (fun t => mob r (phase t)) := by
      unfold mob
      exact (continuous_const.add phase_cont).div (continuous_const.add (continuous_const.mul phase_cont))
        (fun t => den_ne hr.1.le hr.2 (phase_norm t).le)
    unfold G P Function.uncurry series
    have hc := H.comp (continuous_snd (X := Pair))
    fun_prop
  have E (x : Pair) : (∫ t, G x t) = P x r := by
    have hd : DifferentiableOn ℂ (mob r) disc := by
      simpa using mob_deriv hr.1.le hr.2 (norm_one (α := ℂ))
    have D : DifferentiableOn ℂ (fun z => P x (mob r z)) disc := by
      unfold P series
      fun_prop
    have he := mean_value _ D
    rw [show mob r 0 = (r:ℂ) by simp [mob]] at he
    exact he
  have A (t : UnitAddCircle) : (∫ x, ‖G x t‖) =
      ∫ x : Pair, ‖series m c (phase (x true)) (phase (x false))‖ := by
    obtain ⟨u,hu⟩ := phase_onto _ (mob_norm hr.1.le hr.2 (phase_norm t))
    rw [← integral_add_left_eq_self (μ := volume)
      (fun x : Pair => ‖series m c (phase (x true)) (phase (x false))‖) (fun _ => u)]
    simp only [Pi.add_apply,phase_add,hu,G,P]
  have hi : Integrable (Function.uncurry (fun x t => ‖G x t‖)) (volume.prod volume) := int_cont C.norm
  change (∫ x, ‖P x r‖) ≤ _
  calc
    _ ≤ ∫ x, ∫ t, ‖G x t‖ := by
      refine integral_mono (int_cont (by unfold P series; fun_prop)) hi.integral_prod_left ?_
      intro x
      simp only [Function.uncurry_apply_pair]
      rw [← E]
      exact norm_integral_le_integral_norm _
    _ = _ := by
      rw [integral_integral_swap hi]
      simp_rw [A]
      simp

theorem finite_bound {f : H2} (hf : f ∈ finitePoly) :
    (∫ x, ‖slice (extension (inject f)) r x‖) ≤ ‖inject f‖ := by
  change ∀ᶠ m : ℕ in atTop, ∃ c, f = polynomial m c at hf
  obtain ⟨m,c,rfl⟩ := hf.exists
  have E (x : Pair) : slice (extension (inject (polynomial m c))) r x =
      series m c (r*phase (x true)) (r*phase (x false)) := by
    let p : Bidisk := ⟨(r*phase (x true),r*phase (x false)),scaled_lt hr.1.le hr.2 (phase_norm _).le,
      scaled_lt hr.1.le hr.2 (phase_norm _).le⟩
    exact (extension_eq _ p).trans (eventually_top.mp (disk_reads.poly m c) p)
  simp_rw [E]
  apply (poly_bound hr m c).trans_eq
  change _ = ‖forget (polynomial m c)‖
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [forget_ae (polynomial m c),torus_reads.poly m c] with x he hp
  rw [he,hp]
  rfl

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem approx (f : H1) :
    ∃ v : ℕ → H2, (∀ n, v n ∈ finitePoly) ∧ Tendsto (fun n => inject (v n)) atTop (𝓝 f) := by
  let V := finitePoly.map forgetL
  have H : H1sub ≤ V.topologicalClosure := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨x,rfl⟩
    obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (finite_dense x)
    exact (Submodule.isClosed_topologicalClosure V).mem_of_tendsto
      ((incl.continuous.tendsto x).comp lim)
      (Eventually.of_forall (fun n => Submodule.le_topologicalClosure V (Submodule.mem_map.mpr ⟨u n,hu n,rfl⟩)))
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp
    (show f.val ∈ closure (V : Set Lone) from H f.property)
  choose v hv he using fun n => Submodule.mem_map.mp (show u n ∈ V from hu n)
  refine ⟨v,hv,tendsto_subtype_rng.mpr ?_⟩
  change Tendsto (fun n => forgetL (v n)) _ _
  simp_rw [he]
  exact lim

theorem norm_one_slice (f : H1) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    ENNReal.ofReal (∫ x, ‖slice (extension f) r x‖) = eLpNorm (slice (extension f) r) 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm,ofReal_integral_eq_lintegral_ofReal
    (int_cont (slice_cont (hol_extension f) hr).norm) (Eventually.of_forall (fun _ => norm_nonneg _))]
  simp only [ofReal_norm_eq_enorm]

theorem radial_one (f : H1) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    (∫ x, ‖slice (extension f) r x‖) ≤ ‖f‖ := by
  obtain ⟨v,hv,lim⟩ := approx f
  let u := fun n => inject (v n)
  have he (x : Pair) : Tendsto (fun n => slice (extension (u n)) r x) atTop
      (𝓝 (slice (extension f) r x)) := by
    let p : Bidisk := ⟨(r*phase (x true),r*phase (x false)),scaled_lt hr.1.le hr.2 (phase_norm _).le,
      scaled_lt hr.1.le hr.2 (phase_norm _).le⟩
    change Tendsto (fun n => extension (u n) p.val) atTop (𝓝 (extension f p.val))
    simp_rw [extension_eq]
    exact ((evalOne p).continuous.tendsto f).comp lim
  apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
  rw [norm_one_slice f hr]
  have hl := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := volume) (p := 1)
    (fun n => (slice_cont (hol_extension (u n)) hr).aestronglyMeasurable) _ (ae_of_all _ he)
  have ht : Tendsto (fun n => ENNReal.ofReal ‖u n‖) atTop (𝓝 (ENNReal.ofReal ‖f‖)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim.norm
  refine hl.trans ((liminf_le_liminf ?_).trans_eq ht.liminf_eq)
  apply Eventually.of_forall
  intro n
  exact (norm_one_slice (u n) hr).symm.le.trans (ENNReal.ofReal_le_ofReal (finite_bound hr (hv n)))

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- A nonnegative upper bound for the radial Hardy norm. -/
def Bound (p : ℕ) (g : ℂ × ℂ → ℂ) (A : ℝ) : Prop :=
  Hol g ∧ 0 ≤ A ∧ ∀ r ∈ Set.Ioo (0:ℝ) 1, (∫ x, ‖slice g r x‖ ^ p) ≤ A ^ p

def inside (g : ℂ × ℂ → ℂ) (p : Bidisk) := g p.val
theorem cont_inside {g : ℂ × ℂ → ℂ} (hg : Hol g) : Continuous (inside g) :=
  hg.continuousOn.restrict

theorem radial_two {ν : Measure Bidisk}
    (hb : ∀ v : H2, eLpNorm (evalTwo v) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * ‖v‖))
    {g : ℂ × ℂ → ℂ} {A : ℝ} (hg : Bound 2 g A) :
    eLpNorm (inside g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * A) := by
  obtain ⟨r,_,hr,lim⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 by norm_num)
  choose v hval hev using fun n => slice_lift hg.1 (hr n)
  have hn (n : ℕ) : ‖v n‖ ≤ A := by
    have H : ‖v n‖^2 ≤ A^2 := by
      rw [norm_sq_T]
      refine le_trans (le_of_eq ?_) (hg.2.2 _ (hr n))
      apply integral_congr_ae
      filter_upwards [hval n] with x he
      rw [he]
    nlinarith [hg.2.1]
  have he (p : Bidisk) : Tendsto (fun n => evalTwo (v n) p) atTop (𝓝 (inside g p)) := by
    simp_rw [hev]
    have L : Tendsto (fun n => ((r n:ℂ)*p.val.1,(r n:ℂ)*p.val.2)) atTop (𝓝 p.val) := by
      have l := Complex.continuous_ofReal.continuousAt.tendsto.comp lim
      simpa [Function.comp_def] using (l.mul_const p.val.1).prodMk_nhds (l.mul_const p.val.2)
    exact (hg.1.continuousOn p.val p.property).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨L,
        (Eventually.of_forall (fun n => ⟨scaled_lt (hr n).1.le (hr n).2 p.property.1.le,
          scaled_lt (hr n).1.le (hr n).2 p.property.2.le⟩))⟩)
  have ht := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := ν) (p := 2)
    (fun n => (continuous_two (v n)).aestronglyMeasurable) _ (ae_of_all _ he)
  apply ht.trans
  refine liminf_le_of_le (h := ?_)
  intro b h
  obtain ⟨n,h⟩ := h.exists
  exact h.trans ((hb _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hn n) (by positivity))))

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def ProductSeries (F : ℂ × ℂ → ℂ) : Prop :=
  ∃ (g h : ℕ → ℂ × ℂ → ℂ) (A B : ℕ → ℝ),
    (∀ k, Bound 2 (g k) (A k) ∧ Bound 2 (h k) (B k)) ∧
    Summable (fun k => A k * B k) ∧
    ∀ p ∈ domain, Tendsto (fun n => ∑ k ∈ range n, g k p * h k p) atTop (𝓝 (F p))

theorem integrable_series {ν : Measure Bidisk}
    (embed : ∀ g A, Bound 2 g A → eLpNorm (inside g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * A))
    {F : ℂ × ℂ → ℂ} (hw : ProductSeries F) : Integrable (inside F) ν := by
  obtain ⟨g,h,A,B,hb,hs,hlim⟩ := hw
  let u (k : ℕ) := inside (g k) * inside (h k)
  let S (n : ℕ) := ∑ k ∈ range n, u k
  have mg (k : ℕ) : AEStronglyMeasurable (inside (g k)) ν :=
    (cont_inside (hb k).1.1).aestronglyMeasurable
  have mh (k : ℕ) : AEStronglyMeasurable (inside (h k)) ν :=
    (cont_inside (hb k).2.1).aestronglyMeasurable
  have hm (k : ℕ) : AEStronglyMeasurable (u k) ν := (mg k).mul (mh k)
  have hS (n : ℕ) : AEStronglyMeasurable (S n) ν := by
    change AEStronglyMeasurable (fun x => S n x) ν
    simpa only [S,sum_apply] using
      (show AEStronglyMeasurable (fun x => ∑ k ∈ range n, u k x) ν from
        (range n).aestronglyMeasurable_sum (fun k _ => hm k))
  have hl : ∀ᵐ x ∂ν, Tendsto (fun n => S n x) atTop (𝓝 (inside F x)) := by
    apply ae_of_all
    intro x
    simpa only [S,sum_apply,u,Pi.mul_apply,inside] using hlim x.val x.property
  rw [← memLp_one_iff_integrable]
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hS hl, ?_⟩
  let D (k : ℕ) := Real.sqrt 5532 ^ 2 * (A k * B k)
  have hD : Summable D := hs.mul_left (Real.sqrt 5532 ^ 2)
  have hd (k : ℕ) : 0 ≤ D k := mul_nonneg (sq_nonneg _) (mul_nonneg (hb k).1.2.1 (hb k).2.2.1)
  have ht (k : ℕ) : eLpNorm (u k) 1 ν ≤ ENNReal.ofReal (D k) := by
    calc
      _ ≤ eLpNorm (inside (g k)) 2 ν * eLpNorm (inside (h k)) 2 ν :=
        eLpNorm_smul_le_mul_eLpNorm (mh k) (mg k)
      _ ≤ ENNReal.ofReal (Real.sqrt 5532 * A k) * ENNReal.ofReal (Real.sqrt 5532 * B k) :=
        mul_le_mul' (embed _ _ (hb k).1) (embed _ _ (hb k).2)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (hb k).1.2.1)]
        congr 1
        unfold D
        ring
  apply lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm hS _ hl)
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := ∑' k, D k))
  rw [ENNReal.ofReal_tsum_of_nonneg hd hD]
  refine liminf_le_of_le (h := ?_)
  intro b hb'
  obtain ⟨n,hn⟩ := hb'.exists
  exact hn.trans ((eLpNorm_sum_le (s := range n) (fun i _ => hm i) le_rfl).trans
    ((sum_le_sum (fun i _ => ht i)).trans (ENNReal.sum_le_tsum _)))

theorem separation :
    ∃ (ν : Measure Bidisk) (F : ℂ × ℂ → ℂ), IsProbabilityMeasure ν ∧
      (∃ M, Bound 1 F M) ∧
      (∀ g A, Bound 2 g A → eLpNorm (inside g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * A)) ∧
      ¬ Integrable (inside F) ν ∧ ¬ ProductSeries F := by
  obtain ⟨ν,f,hν,hb,hn,_⟩ := Bidisc.Analytic.counterexample
  have E : inside (extension f) = fun p => evalOne p f := funext (extension_eq f)
  rw [← E] at hn
  have H (g A) (hg : Bound 2 g A) := radial_two hb hg
  refine ⟨ν,extension f,hν,⟨‖f‖,hol_extension f,norm_nonneg _,?_⟩,H,hn,
    fun hw => hn (integrable_series H hw)⟩
  intro r hr
  simpa only [pow_one] using radial_one f hr

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- The same kernel controls point evaluations and differences on the unit ball. -/
def Controlled (u : Bidisk → ℂ) : Prop :=
  (∀ p, ‖u p‖ ≤ ‖kernels.curry p‖ * 2) ∧
  ∀ p q, dist (u p) (u q) ≤ dist (kernels.curry p) (kernels.curry q) * 2

theorem point_control {g : ℂ × ℂ → ℂ} (hg : Bound 2 g 2) : Controlled (inside g) := by
  obtain ⟨r,_,hr,lim⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 by norm_num)
  choose v hval hev using fun n => slice_lift hg.1 (hr n)
  have hn (n : ℕ) : ‖inject (v n)‖ ≤ 2 := by
    have H : ‖v n‖^2 ≤ (2:ℝ)^2 := by
      rw [norm_sq_T]
      refine le_trans (le_of_eq ?_) (hg.2.2 _ (hr n))
      apply integral_congr_ae
      filter_upwards [hval n] with x he
      rw [he]
    have K : ‖inject (v n)‖ ≤ ‖v n‖ := by
      change ‖forget (v n)‖ ≤ ‖(v n).val‖
      rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (forget_ae (v n))]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_le_eLpNorm_of_exponent_le
        (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp (v n).val).1)
    nlinarith
  have he (p : Bidisk) : Tendsto (fun n => testLinear (inject (v n)) (kernels.curry p)) atTop
      (𝓝 (inside g p)) := by
    change Tendsto (fun n => evalTwo (v n) p) _ _
    simp_rw [hev]
    have L : Tendsto (fun n => ((r n:ℂ)*p.val.1,(r n:ℂ)*p.val.2)) atTop (𝓝 p.val) := by
      have l := Complex.continuous_ofReal.continuousAt.tendsto.comp lim
      simpa [Function.comp_def] using (l.mul_const p.val.1).prodMk_nhds (l.mul_const p.val.2)
    exact (hg.1.continuousOn p.val p.property).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨L,Eventually.of_forall (fun n =>
        ⟨scaled_lt (hr n).1.le (hr n).2 p.property.1.le,scaled_lt (hr n).1.le (hr n).2 p.property.2.le⟩)⟩)
  have B (n : ℕ) (u : C(Pair,ℂ)) : ‖testLinear (inject (v n)) u‖ ≤ ‖u‖ * 2 :=
    (Bidisc.Analytic.pairing_bound u (inject (v n)).val).trans (mul_le_mul_of_nonneg_left (hn n) (norm_nonneg _))
  refine ⟨fun p => le_of_tendsto (he p).norm (Eventually.of_forall (fun n => B n _)),fun p q => ?_⟩
  apply le_of_tendsto ((he p).dist (he q))
  apply Eventually.of_forall
  intro n
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact B n _

theorem normal_family {u : ℕ → Bidisk → ℂ} (h : ∀ n, Controlled (u n)) :
    ∃ (φ : ℕ → ℕ) (v : Bidisk → ℂ), StrictMono φ ∧ Continuous v ∧ Controlled v ∧
      ∀ p, Tendsto (fun n => u (φ n) p) atTop (𝓝 (v p)) := by
  letI : Nonempty Bidisk := ⟨⟨(0,0),by simp⟩⟩
  let d := TopologicalSpace.denseSeq Bidisk
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let D (j : ℕ) := Metric.closedBall (0:ℂ) (‖kernels.curry (d j)‖ * 2)
  have hc : IsCompact {x : ℕ → ℂ | ∀ j, x j ∈ D j} := isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  obtain ⟨a,_,φ,hφ,L⟩ := hc.tendsto_subseq (x := fun n j => u n (d j))
    (fun n j => by simpa [D,Metric.mem_closedBall] using (h n).1 (d j))
  have C (p : Bidisk) : CauchySeq (fun n => u (φ n) p) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨j,hj⟩ := hd.exists_mem_open
      (isOpen_lt (continuous_const.dist kernels.curry.continuous) continuous_const :
        IsOpen {q | dist (kernels.curry p) (kernels.curry q) < ε/8})
      ⟨p,by simp [he]⟩
    change dist (kernels.curry p) (kernels.curry (d j)) < ε / 8 at hj
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (tendsto_pi_nhds.mp L j).cauchySeq (ε/2) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have H : dist (u (φ m) (d j)) (u (φ n) (d j)) < ε/2 := hN m hm n hn
    have h₁ := (h (φ m)).2 p (d j)
    have h₂ := (h (φ n)).2 p (d j)
    exact lt_of_le_of_lt (dist_triangle4 _ (u (φ m) (d j)) (u (φ n) (d j)) _)
      (by rw [dist_comm (u (φ n) (d j))]; linarith)
  choose v hv using fun p => cauchySeq_tendsto_of_complete (C p)
  have B : Controlled v := ⟨fun p => le_of_tendsto (hv p).norm
    (Eventually.of_forall fun n => (h (φ n)).1 p),fun p q => le_of_tendsto ((hv p).dist (hv q))
    (Eventually.of_forall fun n => (h (φ n)).2 p q)⟩
  refine ⟨φ,v,hφ,Metric.continuous_iff.mpr ?_,B,hv⟩
  intro p ε he
  obtain ⟨δ,hδ,H⟩ := Metric.continuous_iff.mp kernels.curry.continuous p (ε/2) (by positivity)
  exact ⟨δ,hδ,fun q hq => (B.2 q p).trans_lt (by linarith [H q hq])⟩

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem power_norm {p : ℕ} (hp : 0 < p) (ν : Measure Bidisk) (u : Bidisk → ℂ) :
    eLpNorm u p ν ^ p = ∫⁻ x, ‖u x‖ₑ ^ p ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) (by simp),ENNReal.toReal_natCast,
    one_div,← ENNReal.rpow_natCast,ENNReal.rpow_inv_rpow (by positivity : (p : ℝ) ≠ 0)]
  simp only [ENNReal.rpow_natCast]

theorem even_norm {m : ℕ} (hm : 0 < m) (ν : Measure Bidisk) (u : Bidisk → ℂ) :
    eLpNorm u (↑(2*m:ℕ)) ν ^ (2*m) = eLpNorm (fun x => u x ^ m) 2 ν ^ 2 := by
  have H := power_norm (show 0 < (2:ℕ) by decide) ν (fun x => u x ^ m)
  rw [Nat.cast_ofNat] at H
  rw [power_norm (by omega),H]
  simp only [enorm_pow,← pow_mul,Nat.mul_comm m 2]

abbrev K2 := ENNReal.ofReal (Real.sqrt 5532)
def SquareBound (ν : Measure Bidisk) :=
  ∀ v : H2, eLpNorm (evalTwo v) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * ‖v‖)

theorem even_embedding {m : ℕ} (hm : 0 < m) {ν : Measure Bidisk} (hb : SquareBound ν)
    {g : ℂ × ℂ → ℂ} (hg : Bound (2*m) g 1) :
    eLpNorm (inside g) (↑(2*m:ℕ)) ν ≤ K2 := by
  have h : Bound 2 (fun p => g p ^ m) 1 := by
    refine ⟨hg.1.pow m,zero_le_one,fun r hr => ?_⟩
    simpa only [slice,norm_pow,← pow_mul,Nat.mul_comm m 2,one_pow] using hg.2.2 r hr
  have H := radial_two hb h
  rw [mul_one] at H
  have h1 : 1 ≤ K2 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
  by_contra! hlt
  have E := ENNReal.pow_lt_pow_left hlt (show 2*m ≠ 0 by omega)
  rw [even_norm hm] at E
  exact not_lt_of_ge ((pow_le_pow_left' H 2).trans (pow_le_pow_right₀ h1 (by omega))) E

theorem lower_exponent {m : ℕ} (hm : 0 < m) {g : ℂ × ℂ → ℂ}
    (hg : Bound (2*m) g 1) : Bound 2 g 2 := by
  refine ⟨hg.1,by norm_num,fun r hr => ?_⟩
  have c := (slice_cont hg.1 hr).norm
  have E (x : Pair) : ‖slice g r x‖^2 ≤ 1 + ‖slice g r x‖^(2*m) := by
    rcases le_total ‖slice g r x‖ 1 with h|h
    · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h (by omega)).trans (le_add_of_nonneg_left zero_le_one)
  have he := integral_mono (μ := volume) (int_cont (c.pow 2)) (int_cont (continuous_const.add
    (c.pow (2*m)))) E
  rw [integral_add (integrable_const _) (int_cont (c.pow _)),integral_const,
    measureReal_univ_eq_one,one_smul] at he
  have H := hg.2.2 r hr
  rw [one_pow] at H
  linarith

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem model_limit {μ : Measure Bidisk} (hμ : Model μ)
    {u : ℕ → Bidisk → ℂ} (hu : ∀ j, Continuous (u j)) {b : Bidisk → ℝ} (hb : Continuous b)
    (h : ∀ j p, ‖u j p‖ ≤ b p) (L : ∀ p, Tendsto (fun j => u j p) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (u j) 2 μ ^ 2) atTop (𝓝 0) := by
  obtain ⟨n,N,hN,hn,rfl⟩ := hμ
  let G (j i : ℕ) (x : Pair) := weight n N i x * ‖u j (atRadius n hN i x)‖^2
  have E (i : ℕ) : Tendsto (fun j => ∫ x, G j i x) atTop (𝓝 0) := by
    have hc := atRadius_cont n hN i
    have hw := weight_cont hn N i
    have H := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun j => G j i) (f := fun _ => 0)
      (fun x => weight n N i x * b (atRadius n hN i x)^2)
      (fun j => (hw.mul (((hu j).comp hc).norm.pow 2)).aestronglyMeasurable)
      (int_cont (hw.mul ((hb.comp hc).pow 2))) (by
        intro j
        apply ae_of_all
        intro x
        unfold G
        rw [Real.norm_of_nonneg (mul_nonneg (weight_nn _ _ _ _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h j _) 2) (weight_nn _ _ _ _))
      (by
        apply ae_of_all
        intro x
        simpa [G] using ((L (atRadius n hN i x)).norm.pow 2).const_mul (weight n N i x))
    simpa using H
  have H := tendsto_finset_sum (range n) (fun i _ => E i)
  simp_rw [fun j => model_square hn hN (u j) (hu j)]
  simpa [G,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp H

theorem mix_power {p : ℕ} (hp : 0 < p) (μ : ℕ → Measure Bidisk) (u : Bidisk → ℂ) :
    eLpNorm u p (mix μ) ^ p = ∑' k, ENNReal.ofReal (w k) * (eLpNorm u p (μ k) ^ p) := by
  simp_rw [power_norm hp,mix,lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul]

theorem mix_limit {p : ℕ} (hp : 0 < p) (μ : ℕ → Measure Bidisk) (u : ℕ → Bidisk → ℂ)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (h : ∀ j k, eLpNorm (u j) p (μ k) ≤ B)
    (L : ∀ k, Tendsto (fun j => eLpNorm (u j) p (μ k) ^ p) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (u j) p (mix μ)) atTop (𝓝 0) := by
  have H := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := fun j k => ENNReal.ofReal (w k) * (eLpNorm (u j) p (μ k) ^ p)) (f := fun _ => 0)
    (fun k => ENNReal.ofReal (w k) * B^p) (fun _ => measurable_of_countable _)
    (fun j => Eventually.of_forall (fun k => mul_le_mul' le_rfl (pow_le_pow_left' (h j k) p)))
    (by rw [lintegral_count,ENNReal.tsum_mul_right,wsum,one_mul]; exact ENNReal.pow_ne_top hB)
    (by
      apply ae_of_all
      intro k
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (w k)) (L k)
        (Or.inr ENNReal.ofReal_ne_top))
  simp only [lintegral_count,← mix_power hp,tsum_zero] at H
  have H' := H.ennrpow_const (p:ℝ)⁻¹
  simp only [← ENNReal.rpow_natCast,ENNReal.rpow_rpow_inv (by positivity : (p:ℝ) ≠ 0),
    ENNReal.zero_rpow_of_pos (by positivity : 0 < (p:ℝ)⁻¹)] at H'
  exact H'

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- Sequential compactness of the image of the radial unit ball, in Lᵖ. -/
def CompactEmbedding (p : ℕ) (ν : Measure Bidisk) : Prop :=
  (∀ g, Bound p g 1 → eLpNorm (inside g) p ν ≤ K2) ∧
  ∀ g : ℕ → ℂ × ℂ → ℂ, (∀ n, Bound p (g n) 1) →
    ∃ (φ : ℕ → ℕ) (v : Bidisk → ℂ), StrictMono φ ∧ MemLp v p ν ∧
      Tendsto (fun n => eLpNorm (inside (g (φ n)) - v) p ν) atTop (𝓝 0)

theorem compact_even {ν : Measure Bidisk} (mixing : Mixture ν) (emb : SquareBound ν)
    {m : ℕ} (hm : 0 < m) : CompactEmbedding (2*m) ν := by
  refine ⟨fun _ h => even_embedding hm emb h,?_⟩
  intro g hg
  obtain ⟨φ,v,hφ,hv,bv,L⟩ := normal_family
    (fun n => point_control (lower_exponent hm (hg n)))
  let u (j : ℕ) := inside (g (φ j))
  have C (j : ℕ) : Continuous (u j) := cont_inside (hg _).1
  have K (j : ℕ) : Controlled (u j) := point_control (lower_exponent hm (hg _))
  have hvb (ρ : Measure Bidisk) (hρ : SquareBound ρ) : eLpNorm v (↑(2*m:ℕ)) ρ ≤ K2 := by
    have H := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := ρ) (p := ↑(2*m:ℕ))
      (fun j => (C j).aestronglyMeasurable) v (ae_of_all _ L)
    refine H.trans (liminf_le_of_le (h := ?_))
    intro b hb
    obtain ⟨j,hj⟩ := hb.exists
    exact hj.trans (even_embedding hm hρ (hg _))
  refine ⟨φ,v,hφ,⟨hv.aestronglyMeasurable,(hvb _ emb).trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  obtain ⟨μ,rfl,hμ⟩ := mixing
  apply mix_limit (p := 2*m) (by omega) μ (fun j => u j - v)
    (B := K2 + K2) (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)
  · intro j k
    have H : 1 ≤ (↑(2*m:ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ 2*m by omega)
    exact (eLpNorm_sub_le (C j).aestronglyMeasurable hv.aestronglyMeasurable H).trans
      (add_le_add (even_embedding hm (hμ k).2 (hg _)) (hvb _ (hμ k).2))
  · intro k
    simp_rw [even_norm hm]
    apply model_limit (hμ k).1 (fun j => ((C j).sub hv).pow m)
      (b := fun p => (‖kernels.curry p‖ * 2 + ‖kernels.curry p‖ * 2)^m) (by fun_prop)
    · intro j p
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add ((K j).1 p) (bv.1 p))) m
    · intro p
      simpa only [sub_self,zero_pow hm.ne'] using ((L p).sub_const (v p)).pow m

theorem compact_separation :
    ∃ (ν : Measure Bidisk) (F : ℂ × ℂ → ℂ), IsProbabilityMeasure ν ∧
      (∃ M, Bound 1 F M) ∧
      (∀ g A, Bound 2 g A → eLpNorm (inside g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * A)) ∧
      (∀ m : ℕ, 0 < m → CompactEmbedding (2*m) ν) ∧
      ¬ Integrable (inside F) ν ∧ ¬ ProductSeries F := by
  obtain ⟨ν,f,hν,hb,hn,_,hm⟩ := Bidisc.Analytic.constructed
  have E : inside (extension f) = fun p => evalOne p f := funext (extension_eq f)
  rw [← E] at hn
  have H (g A) (hg : Bound 2 g A) := radial_two hb hg
  refine ⟨ν,extension f,hν,⟨‖f‖,hol_extension f,norm_nonneg _,?_⟩,H,
    fun _ h => compact_even hm hb h,hn,fun hw => hn (integrable_series H hw)⟩
  intro r hr
  simpa only [pow_one] using radial_one f hr

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def torusPoint {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (x : Pair) : Bidisk :=
  ⟨(r*phase (x true),r*phase (x false)),scaled_lt hr.1.le hr.2 (phase_norm _).le,
    scaled_lt hr.1.le hr.2 (phase_norm _).le⟩

theorem square_mean {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (f : H2) :
    eLpNorm (slice (extension (inject f)) r) 2 volume ≤ ENNReal.ofReal ‖f‖ := by
  have C : Continuous (torusPoint hr) := by apply Continuous.subtype_mk; fun_prop
  have E : slice (extension (inject f)) r = evalTwo f ∘ torusPoint hr :=
    funext (fun x => extension_eq _ (torusPoint hr x))
  rw [E,← eLpNorm_map_measure (continuous_two f).aestronglyMeasurable C.aemeasurable,← one_mul ‖f‖]
  apply extend_square
  intro u hu
  rw [eLpNorm_map_measure (continuous_two u).aestronglyMeasurable C.aemeasurable,one_mul]
  change ∀ᶠ m : ℕ in atTop, ∃ c, u = polynomial m c at hu
  obtain ⟨m,c,rfl⟩ := hu.exists
  let d (i j : ℕ) := ((r:ℂ)^i * (r:ℂ)^j) * c i j
  have ha : (evalTwo (polynomial m c) ∘ torusPoint hr) =ᵐ[volume] onT (polynomial m d) := by
    filter_upwards [torus_reads.poly m d] with x he
    rw [he,Function.comp_apply,eventually_top.mp (disk_reads.poly m c)]
    unfold series
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [pointCoord,torusPoint,rot,d,if_true,Bool.false_eq_true,if_false,mul_pow]
    ring
  have h : ‖polynomial m d‖ ≤ ‖polynomial m c‖ := by
    have H (a : ℕ → ℕ → ℂ) : ‖polynomial m a‖^2 = mass m a :=
      poly_norm _ _ _ actual_axes _ _ _
    have hi : mass m d ≤ mass m c := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      apply pow_le_pow_left₀ (norm_nonneg _)
      unfold d
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
      exact mul_le_one₀ (pow_le_one₀ hr.1.le hr.2.le) (pow_nonneg hr.1.le _) (pow_le_one₀ hr.1.le hr.2.le)
    rw [← H,← H] at hi
    nlinarith [norm_nonneg (polynomial m c)]
  rw [eLpNorm_congr_ae ha]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h)
  change eLpNorm (polynomial m d).val 2 volume ≤ ENNReal.ofReal ‖(polynomial m d).val‖
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- Small L¹ norm and bounded L² norm imply small Lᵖ norm, uniformly in the radius. -/
theorem split_power_bound {p T x : ℝ} (hp : 1 ≤ p) (hp' : p < 2) (hT : 1 ≤ T) (hx : 0 ≤ x) :
    x ^ p ≤ T * x + T ^ (-(2-p)) * x^2 := by
  have ht : 0 < T := by linarith
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  rcases le_total x T with H|H
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [show p = (p-1)+1 by ring,Real.rpow_add h,Real.rpow_one]
    apply mul_le_mul_of_nonneg_right _ hx
    exact (Real.rpow_le_rpow hx H (by linarith : 0 ≤ p-1)).trans
      ((Real.rpow_le_rpow_of_exponent_le hT (by linarith : p-1 ≤ 1)).trans_eq (Real.rpow_one _))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have e : x ^ p = x ^ (-(2-p)) * x^2 := by
      rw [← Real.rpow_two,← Real.rpow_add h]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht H (by linarith)) (sq_nonneg _)

theorem small_means {p a : ℝ} (hp : 1 ≤ p) (hp' : p < 2) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : H2, ‖inject f‖ < δ → ‖f‖ ^ 2 ≤ 2 →
      ∀ r ∈ Set.Ioo (0:ℝ) 1, eLpNorm (slice (extension (inject f)) r)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal a := by
  have hpos : 0 < p := by linarith
  have tiny := (tendsto_rpow_neg_atTop (sub_pos.mpr hp')).eventually
    (gt_mem_nhds (show (0:ℝ) < a^p/4 by positivity))
  obtain ⟨T,ht,hT⟩ := (tiny.and (eventually_ge_atTop 1)).exists
  have htp : 0 < T := by linarith
  refine ⟨a^p/2/T,by positivity,?_⟩
  intro f h1 h2 r hr
  let u := slice (extension (inject f)) r
  have C : Continuous u := slice_cont (hol_extension _) hr
  have E : (∫ x, ‖u x‖^2) ≤ 2 := by
    have H := pow_le_pow_left' (square_mean hr f) 2
    have h : eLpNorm u 2 volume ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ (2:ℕ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp), ENNReal.toReal_ofNat,
        one_div,← ENNReal.rpow_two, ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0)]
      simp only [ENNReal.rpow_two]
    change eLpNorm u 2 volume ^ 2 ≤ _ at H
    rw [h,← ENNReal.ofReal_pow (norm_nonneg _)] at H
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (int_cont (C.norm.pow 2))
      (Eventually.of_forall (fun _ => sq_nonneg _))]
    simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
    exact H.trans (ENNReal.ofReal_le_ofReal h2)
  have I : Integrable (fun x => ‖u x‖ ^ p) volume := int_cont (μ := volume) ((Real.continuous_rpow_const hpos.le).comp C.norm)
  have A : (∫ x, ‖u x‖ ^ p) ≤ a ^ p := by
    have hI := (int_cont (μ := volume) C.norm).const_mul T
    have hJ := (int_cont (μ := volume) (C.norm.pow 2)).const_mul (T ^ (-(2-p)))
    have hh := integral_mono I (hI.add hJ) (fun x => split_power_bound hp hp' hT (norm_nonneg (u x)))
    simp only [Pi.add_apply] at hh
    rw [integral_add hI hJ,integral_const_mul,integral_const_mul] at hh
    have hfirst : T * (∫ x, ‖u x‖) < a^p/2 := by
      rw [mul_comm]
      exact (lt_div_iff₀ htp).mp ((radial_one (inject f) hr).trans_lt h1)
    have hsecond := mul_le_mul_of_nonneg_left E (by positivity : 0 ≤ T ^ (-(2-p)))
    change T ^ (-(2-p)) < a ^ p/4 at ht
    exact hh.trans (by linarith)
  apply (ENNReal.rpow_le_rpow_iff hpos).mp
  rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hpos.le,one_div,ENNReal.rpow_inv_rpow hpos.ne',
    ENNReal.ofReal_rpow_of_nonneg ha.le hpos.le]
  have H := ENNReal.ofReal_le_ofReal A
  rw [ofReal_integral_eq_lintegral_ofReal I
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)] at H
  simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le,ofReal_norm_eq_enorm] at H
  exact H

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def gap (k : ℕ) := 1 / ((k:ℝ)+1)
theorem gap_pos (k : ℕ) : 0 < gap k := by unfold gap; positivity
theorem gap_lim : Tendsto gap atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem slice_scale (f : H1) (a : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    slice (extension (a • f)) r = a • slice (extension f) r := by
  funext x
  change extension (a • f) (torusPoint hr x).val = a • extension f (torusPoint hr x).val
  rw [extension_eq,extension_eq,map_smul]

structure Stage (k : ℕ) where
  μ : Measure Bidisk
  f : H1
  prob : IsProbabilityMeasure μ
  model : Model μ
  square : SquareBound μ
  small : ‖f‖ ≤ w k
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Set.Ioo (0:ℝ) 1,
    eLpNorm (slice (extension f) r) 2 volume ≤ ENNReal.ofReal B
  tiny : ∀ r ∈ Set.Ioo (0:ℝ) 1,
    eLpNorm (slice (extension f) r) (ENNReal.ofReal (2 - gap k)) volume ≤ ENNReal.ofReal (w k)
  large : ∃ (R : ℝ) (s : Set Bidisk), 1 ≤ R ∧ (k:ℝ) ≤ R ^ gap k * (w k * (1/4)) ∧
    MeasurableSet s ∧ ENNReal.ofReal (1/4) ≤ μ s ∧ ∀ p ∈ s, 2 * R ≤ ‖evalOne p f‖

theorem stages_with (k : ℕ) (Q : Measure Bidisk → Prop)
    (hQ : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N, Q (modelMeasure n hN)) :
    ∃ s : Stage k, Q s.μ := by
  have hw := wpos k
  have grow := (tendsto_rpow_atTop (gap_pos k)).atTop_mul_const
    (show 0 < w k * (1/4) by positivity)
  obtain ⟨R,hR,big⟩ := ((eventually_ge_atTop (1:ℝ)).and (grow.eventually (eventually_ge_atTop (k:ℝ)))).exists
  have ht0 := height_pos
  let t := 2 * R / height
  have ht : 0 < t := by unfold t; exact div_pos (by linarith) ht0
  have hg : gap k ≤ 1 := by unfold gap; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨δ,hδ,H⟩ := small_means (p := 2-gap k) (by linarith) (by linarith [gap_pos k])
    (div_pos hw ht)
  obtain ⟨n,h,hn,hq⟩ := ((finite_tests (lt_min hδ (div_pos hw ht))).and ((eventually_gt_atTop 0).and hQ)).exists
  obtain ⟨N,⟨hN,hp,hs,h₂,hm⟩,hb,hqq⟩ := (h.and ((embedding hn).and hq)).exists
  let u := testVector hn N
  have eq : ‖inject u‖ < min δ (w k / t) := by rw [show u = testVector hn N from rfl,norm_test]; exact hs
  have eq2 : ‖u‖^2 ≤ 2 := by
    rw [norm_sq_T]
    refine le_trans (le_of_eq ?_) h₂.le
    apply integral_congr_ae
    filter_upwards [torus_reads.test hn N] with x hx
    unfold u
    rw [hx]
    rfl
  refine ⟨⟨modelMeasure n hN,t • inject u,hp,⟨n,N,hN,hn,rfl⟩,hb hN,?_,?_,?_,?_⟩,hqq hN⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm]
    exact ((lt_div_iff₀ ht).mp (lt_min_iff.mp eq).2).le
  · refine ⟨t * ‖u‖,by positivity,fun r hr => ?_⟩
    rw [slice_scale _ _ hr,eLpNorm_const_smul,Real.enorm_of_nonneg ht.le,ENNReal.ofReal_mul ht.le]
    exact mul_le_mul' le_rfl (square_mean hr u)
  · intro r hr
    rw [slice_scale _ _ hr,eLpNorm_const_smul,Real.enorm_of_nonneg ht.le]
    refine (mul_le_mul' le_rfl (H u (lt_min_iff.mp eq).1 eq2 r hr)).trans_eq ?_
    rw [← ENNReal.ofReal_mul ht.le,mul_div_cancel₀ _ ht.ne']
  · refine ⟨R,largeSet n N,hR,big,large_meas hn N,hm,fun p he => ?_⟩
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    unfold u
    rw [true_test]
    exact le_trans (le_of_eq (div_mul_cancel₀ (2*R) ht0.ne').symm) (mul_le_mul_of_nonneg_left he ht.le)

theorem stages (k : ℕ) : Nonempty (Stage k) := by
  obtain ⟨s,_⟩ := stages_with k (fun _ => True) (by simp)
  exact ⟨s⟩

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

abbrev Cube := ℕ → Set.Icc (0:ℝ) 1
abbrev Family := (k : ℕ) → Stage k
def totalMeasure (s : Family) := mix (fun k => (s k).μ)
def summand (s : Family) (x : Cube) (k : ℕ) := (x k).val • (s k).f
def combineSeries (s : Family) (x : Cube) : H1 := ∑' k, summand s x k

theorem summand_le (s : Family) (x : Cube) (k : ℕ) : ‖summand s x k‖ ≤ w k := by
  rw [summand,norm_smul,Real.norm_eq_abs,abs_of_nonneg (x k).property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (x k).property.2).trans (s k).small

theorem sums (s : Family) (x : Cube) : Summable (summand s x) :=
  Summable.of_norm_bounded w (summable_geometric_two' 1) (summand_le s x)

theorem series_cont (s : Family) : Continuous (combineSeries s) :=
  continuous_tsum (f := fun k x => summand s x k)
    (fun k => (continuous_subtype_val.comp (continuous_apply k)).smul continuous_const)
    (summable_geometric_two' 1) (fun k x => summand_le s x k)

def replaceAt (x : Cube) (c : Set.Icc (0:ℝ) 1) (k : ℕ) : Cube :=
  fun i => if i = k then c else x i

theorem replace_lim (x : Cube) (c : Set.Icc (0:ℝ) 1) :
    Tendsto (replaceAt x c) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with k hk
  simp [replaceAt,hk.ne]

theorem replace_diff (s : Family) (x : Cube) (k : ℕ) :
    combineSeries s (replaceAt x 1 k) - combineSeries s (replaceAt x 0 k) = (s k).f := by
  unfold combineSeries
  rw [← (sums s _).tsum_sub (sums s _),tsum_eq_single k]
  · simp [summand,replaceAt]
  · intro j hj
    simp [summand,replaceAt,hj]

def integralPower (ν : Measure Bidisk) (q : ℝ) (f : H1) :=
  ∫⁻ p, ‖evalOne p f‖ₑ ^ q ∂ν

theorem split_lower (s : Family) {k : ℕ} {q : ℝ} (hq : gap k ≤ q)
    (f g : H1) (hfg : f-g = (s k).f) :
    (k:ℝ≥0∞) ≤ integralPower (totalMeasure s) q f + integralPower (totalMeasure s) q g := by
  obtain ⟨R,U,hR,hk,hU,hμ,hf⟩ := (s k).large
  have hn : 0 ≤ R := by linarith
  have hm : ENNReal.ofReal (w k*(1/4)) ≤ totalMeasure s U := by
    rw [totalMeasure,mix,Measure.sum_apply _ hU,ENNReal.ofReal_mul (wpos k).le]
    refine le_trans ?_ (ENNReal.le_tsum (f := fun i => (ENNReal.ofReal (w i) • (s i).μ) U) k)
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul' le_rfl hμ
  unfold integralPower
  have meas : Measurable (fun p => ‖evalOne p f‖ₑ ^ q) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_enorm.comp (continuous_one f).measurable)
  rw [← lintegral_add_left meas]
  have low := ENNReal.ofReal_le_ofReal hk
  rw [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (Real.rpow_nonneg hn _)] at low
  refine low.trans ((mul_le_mul' le_rfl hm).trans ?_)
  rw [← lintegral_indicator_const hU]
  apply lintegral_mono
  intro p
  by_cases hp : p ∈ U
  · rw [Set.indicator_of_mem hp,← ENNReal.ofReal_rpow_of_nonneg hn (gap_pos k).le]
    have H := hf p hp
    rw [← hfg,map_sub] at H
    have le : R ≤ ‖evalOne p f‖ ∨ R ≤ ‖evalOne p g‖ := by
      apply or_iff_not_imp_left.mpr
      intro h
      have hn1 := lt_of_not_ge h
      linarith [norm_sub_le (evalOne p f) (evalOne p g)]
    apply le_trans (ENNReal.rpow_le_rpow_of_exponent_le
      (show 1 ≤ ENNReal.ofReal R by simpa using ENNReal.ofReal_le_ofReal hR) hq)
    have hq0 := (gap_pos k).le.trans hq
    rcases le with h|h
    · exact le_add_right (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal h).trans_eq
        (ofReal_norm_eq_enorm _)) hq0)
    · exact le_add_left (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal h).trans_eq
        (ofReal_norm_eq_enorm _)) hq0)
  · rw [Set.indicator_of_not_mem hp]
    exact bot_le

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem power_closed (s : Family) (q : ℝ) (M : ℝ≥0∞) :
    IsClosed {x | integralPower (totalMeasure s) q (combineSeries s x) ≤ M} := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro u x hu hx
  let V (n : ℕ) (p : Bidisk) := ‖evalOne p (combineSeries s (u n))‖ₑ ^ q
  have hm (n : ℕ) : Measurable (V n) :=
    ENNReal.continuous_rpow_const.measurable.comp
      (measurable_enorm.comp (continuous_one _).measurable)
  have he (p : Bidisk) : liminf (fun n => V n p) atTop =
      ‖evalOne p (combineSeries s x)‖ₑ ^ q :=
    (((((evalOne p).continuous.comp (series_cont s)).tendsto x).comp hx).enorm.ennrpow_const q).liminf_eq
  have H := lintegral_liminf_le (μ := totalMeasure s) hm
  simp_rw [he] at H
  refine H.trans (liminf_le_of_le (h := ?_))
  intro b hb
  obtain ⟨i,hi⟩ := hb.exists
  exact hi.trans (hu i)

theorem simultaneous (s : Family) :
    ∃ x : Cube, ∀ q : ℝ, 0 < q → integralPower (totalMeasure s) q (combineSeries s x) = ⊤ := by
  let V (i : ℕ × ℕ) := {x | integralPower (totalMeasure s) (gap i.1) (combineSeries s x) ≤ (i.2:ℝ≥0∞)}
  have closed (i : ℕ × ℕ) : IsClosed (V i) := power_closed s _ _
  haveI : IsProbabilityMeasure (totalMeasure s) := mix_probability _ (fun k => (s k).prob)
  by_contra! h
  have cover : ⋃ i, V i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨q,hq,hf⟩ := h x
    obtain ⟨j,hj⟩ := (gap_lim.eventually (gt_mem_nhds hq)).exists
    let u (p : Bidisk) := evalOne p (combineSeries s x)
    have hfin : eLpNorm u (ENNReal.ofReal q) (totalMeasure s) < ⊤ := by
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hq.le]
      exact lt_top_iff_ne_top.mpr hf
    have H := (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hj.le)
      (continuous_one (combineSeries s x)).aestronglyMeasurable).trans_lt hfin
    have gj := gap_pos j
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal gj.le] at H
    obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt H.ne
    exact Set.mem_iUnion.mpr ⟨(j,m),hm.le⟩
  obtain ⟨⟨j,m⟩,x,hx⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  have E (c : Set.Icc (0:ℝ) 1) : ∀ᶠ k in atTop, replaceAt x c k ∈ V (j,m) :=
    (replace_lim x c).eventually (mem_interior_iff_mem_nhds.mp hx)
  have B := ENNReal.tendsto_nat_nhds_top.eventually
    (lt_mem_nhds (show (m:ℝ≥0∞) + m < ⊤ by finiteness))
  obtain ⟨k,hk,hq,h1,h0⟩ := (B.and ((gap_lim.eventually (gt_mem_nhds (gap_pos j))).and
    ((E 1).and (E 0)))).exists
  have lower := split_lower s hq.le _ _ (replace_diff s x k)
  exact not_lt_of_ge (lower.trans (add_le_add h1 h0)) hk

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem budgets (s : Family) (x : Cube) {p : ℝ} (hp : p < 2) :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧ ∀ k, ∀ r ∈ Set.Ioo (0:ℝ) 1,
      eLpNorm (slice (extension (summand s x k)) r) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (B k) := by
  choose D hd H using fun k => (s k).bound
  let B (k : ℕ) := if p ≤ 2-gap k then w k else D k
  have he : w =ᶠ[atTop] B := by
    filter_upwards [gap_lim.eventually (gt_mem_nhds (sub_pos.mpr hp))] with k hk
    simp [B,show p ≤ 2-gap k by linarith]
  have hw : Summable w := summable_geometric_two' 1
  refine ⟨B,hw.congr_atTop he,fun k => ?_,?_⟩
  · unfold B
    split
    · exact (wpos k).le
    · exact hd _
  intro k r hr
  have meas := (slice_cont (hol_extension (s k).f) hr).aestronglyMeasurable (μ := volume)
  unfold summand
  rw [slice_scale _ _ hr,eLpNorm_const_smul,Real.enorm_of_nonneg (x k).property.1]
  refine le_trans (mul_le_of_le_one_left' (show ENNReal.ofReal (x k).val ≤ 1 by
    simpa using ENNReal.ofReal_le_ofReal (x k).property.2)) ?_
  unfold B
  split
  · next h => exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal h) meas).trans ((s k).tiny r hr)
  · have H2 : ENNReal.ofReal p ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hp.le
    exact (eLpNorm_le_eLpNorm_of_exponent_le H2 meas).trans (H k r hr)

theorem series_means (s : Family) (x : Cube) {p : ℝ} (h1 : 1 ≤ p) (hp : p < 2) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ r ∈ Set.Ioo (0:ℝ) 1,
      eLpNorm (slice (extension (combineSeries s x)) r) (ENNReal.ofReal p) volume ≤ B := by
  obtain ⟨B,hB,hb,H⟩ := budgets s x hp
  refine ⟨ENNReal.ofReal (∑' k, B k),ENNReal.ofReal_lt_top,?_⟩
  intro r hr
  let u (k : ℕ) := slice (extension (summand s x k)) r
  let S (n : ℕ) := ∑ k ∈ range n, u k
  have hm (k : ℕ) : AEStronglyMeasurable (u k) volume :=
    (slice_cont (hol_extension _) hr).aestronglyMeasurable
  have hS (n : ℕ) : AEStronglyMeasurable (S n) volume := by
    change AEStronglyMeasurable (fun t => S n t) volume
    simpa only [S,sum_apply] using
      (show AEStronglyMeasurable (fun t => ∑ k ∈ range n, u k t) volume from
        (range n).aestronglyMeasurable_sum (fun k _ => hm k))
  have L (t : Pair) : Tendsto (fun n => S n t) atTop
      (𝓝 (slice (extension (combineSeries s x)) r t)) := by
    let z := torusPoint hr t
    have hu (k : ℕ) : u k t = evalOne z (summand s x k) := extension_eq _ z
    change Tendsto _ _ (𝓝 (extension (combineSeries s x) z.val))
    rw [extension_eq]
    simpa only [S,sum_apply,hu,Function.comp_def,map_sum] using
      ((evalOne z).continuous.tendsto (combineSeries s x)).comp (sums s x).hasSum.tendsto_sum_nat
  have he := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := volume) (p := ENNReal.ofReal p)
    hS _ (ae_of_all _ L)
  rw [ENNReal.ofReal_tsum_of_nonneg hb hB]
  refine he.trans (liminf_le_of_le (h := ?_))
  intro b h
  obtain ⟨n,hn⟩ := h.exists
  have H1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal h1
  exact hn.trans ((eLpNorm_sum_le (s := range n) (fun k _ => hm k) H1).trans
    ((sum_le_sum (fun k _ => H k r hr)).trans (ENNReal.sum_le_tsum _)))

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def AllBelow (G : ℂ × ℂ → ℂ) : Prop :=
  Hol G ∧ ∀ p : ℝ, 0 < p → p < 2 →
    ∃ B : ℝ, ∀ r ∈ Set.Ioo (0:ℝ) 1, (∫ x, ‖slice G r x‖ ^ p) ≤ B

theorem all_means (s : Family) (x : Cube) : AllBelow (extension (combineSeries s x)) := by
  let G := extension (combineSeries s x)
  refine ⟨hol_extension _,?_⟩
  intro p h0 hp
  obtain ⟨B,hB,H⟩ := series_means s x (le_max_left 1 p)
    (max_lt (by norm_num) hp)
  refine ⟨(B^p).toReal,?_⟩
  intro r hr
  have C : Continuous (slice G r) := slice_cont (hol_extension _) hr
  have he := (eLpNorm_le_eLpNorm_of_exponent_le
    (ENNReal.ofReal_le_ofReal (le_max_right 1 p)) C.aestronglyMeasurable).trans (H r hr)
  have he' := ENNReal.rpow_le_rpow he h0.le
  rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h0.le,one_div,ENNReal.rpow_inv_rpow h0.ne'] at he'
  have I : Integrable (fun y => ‖slice G r y‖ ^ p) volume :=
    int_cont ((Real.continuous_rpow_const h0.le).comp C.norm)
  have IN : 0 ≤ ∫ y, ‖slice G r y‖ ^ p := integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  change (∫ y, ‖slice G r y‖ ^ p) ≤ _
  rw [← ENNReal.toReal_ofReal IN]
  apply ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg h0.le hB.ne)
  rw [ofReal_integral_eq_lintegral_ofReal I
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h0.le,ofReal_norm_eq_enorm]
  exact he'

theorem all_exponents :
    ∃ (ν : Measure Bidisk) (G : ℂ × ℂ → ℂ), IsProbabilityMeasure ν ∧
      AllBelow G ∧
      (∀ g A, Bound 2 g A → eLpNorm (inside g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * A)) ∧
      (∀ m : ℕ, 0 < m → CompactEmbedding (2*m) ν) ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z, ‖inside G z‖ₑ ^ q ∂ν) = ⊤) ∧
      ¬ ProductSeries G := by
  let s : Family := fun k => Classical.choice (stages k)
  obtain ⟨x,hx⟩ := simultaneous s
  let ν := totalMeasure s
  let G := extension (combineSeries s x)
  have hm : Mixture ν := ⟨fun k => (s k).μ,rfl,fun k => ⟨(s k).model,(s k).square⟩⟩
  have he : SquareBound ν := fun v => mix_bound (fun k => (s k).μ) _ _ (fun k => (s k).square v)
  have H (g A) (hg : Bound 2 g A) := radial_two he hg
  have hdiv (q : ℝ) (hq : 0 < q) : (∫⁻ z, ‖inside G z‖ₑ ^ q ∂ν) = ⊤ := by
    have E : inside G = fun z => evalOne z (combineSeries s x) := funext (extension_eq _)
    rw [E]
    exact hx q hq
  refine ⟨ν,G,mix_probability (fun k => (s k).μ) (fun k => (s k).prob),all_means s x,H,
    fun m h => compact_even hm he h,hdiv,?_⟩
  intro hw
  have hf := (memLp_one_iff_integrable.mpr (integrable_series H hw)).2
  have inf := hdiv 1 zero_lt_one
  simp only [ENNReal.rpow_one] at inf
  rw [eLpNorm_one_eq_lintegral_enorm,inf] at hf
  exact lt_irrefl _ hf

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def P (a : ℂ) (t : UnitAddCircle) : ℝ := 2 * (cauchy a t).re - 1

theorem P_cont {a : ℂ} (ha : ‖a‖ < 1) : Continuous (P a) :=
  (continuous_const.mul (Complex.continuous_re.comp (cauchy_cont ha))).sub continuous_const

theorem P_nn {a : ℂ} (ha : ‖a‖ < 1) (t : UnitAddCircle) : 0 ≤ P a t := by
  let z := a * conj (phase t)
  have hz : ‖z‖ < 1 := by simpa [z,norm_mul] using ha
  have hn : 0 < Complex.normSq (1-z) := Complex.normSq_pos.mpr (cauchy_ne ha t)
  have h : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  change 0 ≤ 2 * ((1-z)⁻¹).re - 1
  rw [Complex.inv_re,← mul_div_assoc,sub_nonneg,le_div_iff₀ hn]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im] at *
  nlinarith

theorem P_repr (a : ℂ) (t : UnitAddCircle) :
    (P a t : ℂ) = cauchy a t + conj (cauchy a t) - 1 := by
  rw [P,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_one,
    Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem poisson_eval (f : ℂ → ℂ) (h : DifferentiableOn ℂ f disc)
    {a : ℂ} (ha : ‖a‖ < 1) : (∫ t, (P a t:ℂ) * f (phase t)) = f a := by
  have H := mean_value (fun z => (1-conj a*z)⁻¹ * f z) (by
    apply DifferentiableOn.mul _ h
    apply DifferentiableOn.inv (by fun_prop)
    intro z hz
    refine norm_pos_iff.mp (one_sub_pos ?_)
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (disc_norm hz)).trans_lt ha)
  simp only [mul_zero,sub_zero,inv_one,one_mul] at H
  have hc : Continuous (fun t => f (phase t)) := h.continuousOn.comp_continuous
    phase_cont (by intro t; simp [disc,Metric.mem_closedBall])
  have e (t : UnitAddCircle) : conj (cauchy a t) = (1-conj a*phase t)⁻¹ := by simp [cauchy]
  simp_rw [P_repr,sub_mul,add_mul,one_mul]
  have hi := int_cont (μ := volume) ((cauchy_cont ha).mul hc)
  have hj : Integrable (fun t => conj (cauchy a t) * f (phase t)) :=
    int_cont ((cauchy_cont ha).star.mul hc)
  rw [integral_sub (by exact hi.add hj) (int_cont hc),integral_add hi hj,
    reproduce f h ha,mean_value f h]
  simp_rw [e,H]
  ring

def pk (p : Bidisk) (x : Pair) : ℝ := P p.val.1 (x true) * P p.val.2 (x false)
theorem pk_nn (p : Bidisk) (x : Pair) : 0 ≤ pk p x :=
  mul_nonneg (P_nn p.property.1 _) (P_nn p.property.2 _)
theorem pk_cont (p : Bidisk) : Continuous (pk p) :=
  ((P_cont p.property.1).comp (continuous_apply true)).mul ((P_cont p.property.2).comp (continuous_apply false))

theorem double_eval (p : Bidisk) (g : ℂ → ℂ → ℂ)
    (hc : Continuous (fun x : Pair => g (phase (x true)) (phase (x false))))
    (hd : ∀ t : UnitAddCircle, DifferentiableOn ℂ (g (phase t)) disc)
    (he : DifferentiableOn ℂ (fun z => g z p.val.2) disc) :
    (∫ x, (pk p x:ℂ) * g (phase (x true)) (phase (x false))) = g p.val.1 p.val.2 := by
  rw [split_torus (fun x => (pk p x:ℂ) * g (phase (x true)) (phase (x false)))
    ((Complex.continuous_ofReal.comp (pk_cont p)).mul hc)]
  have E (t : UnitAddCircle) :
      (∫ u, (pk p (axes t u):ℂ) * g (phase t) (phase u)) =
      (P p.val.1 t:ℂ) * g (phase t) p.val.2 := by
    change (∫ u, ((P p.val.1 t * P p.val.2 u:ℝ):ℂ) * g (phase t) (phase u)) = _
    simp_rw [Complex.ofReal_mul,mul_assoc,integral_const_mul]
    rw [poisson_eval _ (hd t) p.property.2]
  change (∫ t, ∫ u, (pk p (axes t u):ℂ) * g (phase t) (phase u)) = _
  simp_rw [E]
  exact poisson_eval _ he p.property.1

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

abbrev States := C(Pair,ℂ) →L[ℂ] ℂ
def realState (l : States) := ∀ f g : C(Pair,ℂ), (∀ t, (f t).re = (g t).re) → (l f).re = (l g).re
abbrev unitD := {z : ℂ | ‖z‖ < 1}
def realHol (u : ℂ → ℝ) : Prop :=
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g unitD ∧ ∀ z ∈ unitD, u z = (g z).re
def separately (u : ℂ × ℂ → ℝ) : Prop :=
  ContinuousOn u domain ∧
  (∀ w ∈ unitD, realHol (fun z => u (z,w))) ∧ (∀ z ∈ unitD, realHol (fun w => u (z,w)))

def A (b : Bool) (z : ℂ) : C(Pair,ℂ) := (2:ℂ) • Ring.inverse (denom b z) - 1
def realMap : C(ℂ,ℂ) := ⟨fun z => (z.re:ℂ),Complex.continuous_ofReal.comp Complex.continuous_re⟩
def R (b : Bool) (z : ℂ) := realMap.comp (A b z)
def U (l : States) (p : ℂ × ℂ) : ℝ := (l (R true p.1 * R false p.2)).re

theorem A_diff (b : Bool) : DifferentiableOn ℂ (A b) unitD := by
  have H : Differentiable ℂ (denom b) := by unfold denom; fun_prop
  exact ((differentiableOn_const (2:ℂ)).smul
    (H.differentiableOn.inverse (fun _ hz => denom_unit b hz))).sub (differentiableOn_const _)

theorem R_apply (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) (t : Pair) : R b z t = (P z (t b) : ℂ) := by
  change (((A b z t).re):ℂ) = _
  simp [A, inverse_apply b hz,P,smul_eq_mul]

theorem U_cont (l : States) : ContinuousOn (U l) domain := by
  have H (b : Bool) : ContinuousOn (R b) unitD :=
    realMap.continuous_postcomp.comp_continuousOn (A_diff b).continuousOn
  exact Complex.continuous_re.comp_continuousOn (l.continuous.comp_continuousOn
    (((H true).comp continuous_fst.continuousOn (fun _ hp => hp.1)).mul
     ((H false).comp continuous_snd.continuousOn (fun _ hp => hp.2))))

theorem U_separate {l : States} (hl : realState l) : separately (U l) := by
  refine ⟨U_cont _,?_,?_⟩
  · intro w _
    refine ⟨fun z => l (A true z * R false w),
      l.differentiable.comp_differentiableOn ((A_diff true).mul_const _),?_⟩
    intro z _
    apply hl
    intro t
    simp [R,realMap,Complex.mul_re]
  · intro z _
    refine ⟨fun w => l (R true z * A false w),
      l.differentiable.comp_differentiableOn ((A_diff false).const_mul _),?_⟩
    intro w _
    apply hl
    intro t
    simp [R,realMap,Complex.mul_re]

def asState (v : C(Pair,ℝ)) : States :=
  LinearMap.mkContinuous
    ({toFun := fun g => ∫ t, g t * (v t:ℂ)
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply,add_mul]
        exact integral_add (int_cont (f.continuous.mul (Complex.continuous_ofReal.comp v.continuous)))
          (int_cont (g.continuous.mul (Complex.continuous_ofReal.comp v.continuous)))
      map_smul' := by
        intro c g
        simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,integral_const_mul]}
      : C(Pair,ℂ) →ₗ[ℂ] ℂ) (∫ x, ‖v x‖) (by
        intro f
        change ‖∫ t, f t * (v t:ℂ)‖ ≤ _
        rw [mul_comm,← integral_const_mul]
        apply (norm_integral_le_integral_norm _).trans
        apply integral_mono (int_cont (f.continuous.mul (Complex.continuous_ofReal.comp v.continuous)).norm)
          ((int_cont v.continuous.norm).const_mul _)
        intro t
        change ‖f t * (v t:ℂ)‖ ≤ ‖f‖ * ‖v t‖
        rw [norm_mul,Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _))

theorem asState_norm (v : C(Pair,ℝ)) : ‖asState v‖ ≤ ∫ t, ‖v t‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg (fun _ => norm_nonneg _)) _

theorem asState_real (v : C(Pair,ℝ)) : realState (asState v) := by
  have E (f : C(Pair,ℂ)) : (asState v f).re = ∫ t, (f t).re * v t := by
    have H := integral_re (int_cont (μ := volume)
      (f.continuous.mul (Complex.continuous_ofReal.comp v.continuous)))
    simpa [asState,Complex.mul_re] using H.symm
  intro f g h
  simp_rw [E,h]

theorem poisson_integral (v : C(Pair,ℝ)) (p : Bidisk) : U (asState v) p.val = ∫ t, pk p t * v t := by
  change (∫ t, (R true p.val.1 t * R false p.val.2 t) * (v t:ℂ)).re = _
  simp_rw [R_apply _ p.property.1,R_apply _ p.property.2,← Complex.ofReal_mul,integral_complex_ofReal]
  rfl

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem pk_mass (p : Bidisk) : (∫ x, pk p x) = 1 := by
  have E := double_eval p (fun _ _ => 1) continuous_const
    (fun _ => differentiableOn_const _) (differentiableOn_const _)
  simp only [mul_one,integral_complex_ofReal] at E
  exact_mod_cast E

theorem poisson_range (v : C(Pair,ℝ)) (h : ∀ t, v t ∈ Set.Icc (0:ℝ) 1) (p : Bidisk) :
    U (asState v) p.val ∈ Set.Icc (0:ℝ) 1 := by
  rw [poisson_integral]
  refine ⟨integral_nonneg (fun t => mul_nonneg (pk_nn p t) (h t).1),?_⟩
  apply le_trans _ (pk_mass p).le
  exact integral_mono (int_cont ((pk_cont p).mul v.continuous)) (int_cont (pk_cont p))
    (fun t => mul_le_of_le_one_right (pk_nn p t) (h t).2)

def hs (u : ℂ × ℂ → ℝ) (r : ℝ) (x : Pair) := u (r*phase (x true),r*phase (x false))

variable {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
include hr
theorem hs_cont {u : ℂ × ℂ → ℝ} (hu : separately u) : Continuous (hs u r) :=
  hu.1.comp_continuous (f := fun x : Pair => ((r:ℂ)*phase (x true),(r:ℂ)*phase (x false)))
    (by fun_prop) (fun x => ⟨scaled_lt hr.1.le hr.2 (phase_norm _).le,scaled_lt hr.1.le hr.2 (phase_norm _).le⟩)

theorem real_mean {u : ℂ → ℝ} (hu : realHol u) : (∫ t, u (r * phase t)) = u 0 := by
  obtain ⟨g,hg,e⟩ := hu
  have H := scalar_mean (fun z => g (r*z)) (hg.comp (f := fun z => (r:ℂ)*z)
    (by fun_prop) (fun z hz => scaled_lt hr.1.le hr.2 (disc_norm hz)))
  dsimp only at H
  rw [mul_zero] at H
  rw [e 0 (by simp [unitD]),← H]
  exact integral_congr_ae (ae_of_all _ (fun t => e _ (scaled_lt hr.1.le hr.2 (phase_norm _).le)))

theorem hmean {u : ℂ × ℂ → ℝ} (hu : separately u) : (∫ x, hs u r x) = u (0,0) := by
  have E := split_torus (fun x => (hs u r x:ℂ)) (Complex.continuous_ofReal.comp (hs_cont hr hu))
  simp_rw [integral_complex_ofReal] at E
  have H (t : UnitAddCircle) : (∫ s, hs u r (axes t s)) = u (r*phase t,0) :=
    real_mean hr (hu.2.2 _ (scaled_lt hr.1.le hr.2 (phase_norm t).le))
  rw [Complex.ofReal_inj] at E
  simp_rw [H] at E
  exact E.trans (real_mean hr (hu.2.1 0 (by simp [unitD])))

theorem poisson_moment {v : C(Pair,ℝ)} (h : ∀ t, v t ∈ Set.Icc (0:ℝ) 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ x, ‖hs (U (asState v)) r x‖ ^ p) ≤ ∫ t, v t := by
  have hu := U_separate (asState_real v)
  have hc := hs_cont hr hu
  have E := hmean hr hu
  let o : Bidisk := ⟨(0,0),by simp⟩
  have H : U (asState v) (0,0) = ∫ t, v t := by
    simpa [o,pk,P,cauchy,show (2:ℝ)-1 = 1 by norm_num] using poisson_integral v o
  rw [← H,← E]
  have C : Continuous (fun x => ‖hs (U (asState v)) r x‖ ^ p) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp hc.norm
  apply integral_mono (int_cont C) (int_cont hc)
  intro x
  have hx : hs (U (asState v)) r x ∈ Set.Icc (0:ℝ) 1 := poisson_range v h (torusPoint hr x)
  change ‖hs (U (asState v)) r x‖ ^ p ≤ _
  rw [Real.norm_of_nonneg hx.1]
  rcases hx.1.eq_or_lt with he|he
  · rw [← he,Real.zero_rpow (by linarith : p ≠ 0)]
  · exact (Real.rpow_le_rpow_of_exponent_ge he hx.2 hp).trans_eq (Real.rpow_one _)

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {n : ℕ} (hn : 0 < n) (N : ℕ)
def capped (hn : 0 < n) (N : ℕ) : C(Pair,ℝ) :=
  ⟨fun x => min 1 (∑ i ∈ range n, weight n N i x),continuous_const.min
    (continuous_finset_sum _ (fun i _ => weight_cont hn N i))⟩

theorem cap_range (x : Pair) : capped hn N x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (sum_nonneg (fun i _ => weight_nn n N i x)),min_le_left _ _⟩

theorem cap_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ hn : 0 < n, (∫ x, capped hn N x) < ε := by
  obtain ⟨δ,hd,_,H⟩ := small_tests (half_pos he)
  filter_upwards [H,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (4/((ε/2)*δ^2)))] with n ht h
  filter_upwards [ht] with N hN
  intro hn
  have far (x : Pair) (hx : x ∉ strips n N δ) : (∑ i ∈ range n, weight n N i x) ≤ 4/(n*δ^2) := by
    calc
      _ ≤ ∑ _i ∈ range n, (2/((n:ℝ)*δ))^2 := by
        apply sum_le_sum
        intro i hi
        unfold weight
        apply pow_le_pow_left₀ (norm_nonneg _)
        apply K_far hn (B_unit hn _ (phase_norm _) _).le (B_unit hn _ (phase_norm _) _).le hd
        exact le_of_not_gt (fun e => hx ⟨i,mem_range.mp hi,e⟩)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp; ring
  have hm := (strips_open hn N δ).measurableSet
  have he' : 4/((n:ℝ)*δ^2) < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at h
    linarith
  have E (x : Pair) : capped hn N x ≤ (strips n N δ).indicator (fun _ => (1:ℝ)) x + ε/2 := by
    by_cases hx : x ∈ strips n N δ
    · rw [Set.indicator_of_mem hx]
      exact (cap_range hn N x).2.trans (le_add_of_nonneg_right (by positivity))
    · rw [Set.indicator_of_not_mem hx,zero_add]
      exact (min_le_right _ _).trans ((far x hx).trans he'.le)
  have I := (integrable_const (μ := volume) (1:ℝ)).indicator hm
  have H' := integral_mono (int_cont (capped hn N).continuous) (I.add (integrable_const _)) E
  simp only [Pi.add_apply] at H'
  rw [integral_add I (integrable_const _),integral_indicator hm,setIntegral_const,integral_const,
    smul_eq_mul,mul_one,smul_eq_mul,measureReal_univ_eq_one,one_mul] at H'
  linarith [hN.1]

def bladeK (n N i : ℕ) (z w : ℂ) := K n (B n N z i) (B n N w (n-1-i)) ^ 2
theorem cap_dominates (i : ℕ) (hi : i < n) (p : Bidisk) :
    ‖bladeK n N i p.val.1 p.val.2‖ ≤ U (asState (capped hn N)) p.val := by
  have C : Continuous (fun x : Pair => bladeK n N i (phase (x true)) (phase (x false))) :=
    (K_cont n (B_cont hn N i (phase_cont.comp (continuous_apply true)) (fun _ => (phase_norm _).le))
      (B_cont hn N _ (phase_cont.comp (continuous_apply false)) (fun _ => (phase_norm _).le))).pow 2
  have H := double_eval p (bladeK n N i) C (by
    intro t
    have D := B_diff hn N (n-1-i)
    unfold bladeK K
    fun_prop) (by
    have D := B_diff hn N i
    unfold bladeK K
    fun_prop)
  rw [← H,poisson_integral]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (int_cont ((Complex.continuous_ofReal.comp (pk_cont p)).mul C).norm)
    (int_cont ((pk_cont p).mul (capped hn N).continuous))
  intro t
  change ‖(pk p t:ℂ) * bladeK n N i (phase (t true)) (phase (t false))‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pk_nn p t),bladeK,norm_pow]
  exact mul_le_mul_of_nonneg_left (le_min (weight_le hn N i t)
    (single_le_sum (f := fun j => weight n N j t) (fun _ _ => weight_nn _ _ _ _)
      (mem_range.mpr hi))) (pk_nn p t)

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def huSet {n : ℕ} (hn : 0 < n) (N : ℕ) :=
  {p : Bidisk | 1/8 ≤ U (asState (capped hn N)) p.val}

theorem hu_meas {n : ℕ} (hn : 0 < n) (N : ℕ) : MeasurableSet (huSet hn N) :=
  measurableSet_le measurable_const (U_cont _).restrict.measurable

theorem hu_mass {n : ℕ} (hn : 0 < n) :
    ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N, ENNReal.ofReal (1/4) ≤ modelMeasure n hN (huSet hn N) := by
  have H : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range n, ∀ t, 1/4 ≤ weight n N i t →
      1/8 ≤ U (asState (capped hn N)) (point n N i t) := by
    refine (eventually_all_finset _).mpr ?_
    intro i hi
    filter_upwards [radial_uniform hn (mem_range.mp hi) (by norm_num : (0:ℝ) < 1/8),
      eventually_gt_atTop 0] with N h hN
    intro t ht
    refine le_trans ?_ (cap_dominates hn N i (mem_range.mp hi) (atRadius n hN i t))
    rw [bladeK,norm_pow]
    exact (show 1/8 ≤ weight n N i t - 1/8 by linarith).trans (h t)
  filter_upwards [H] with N h
  intro hN
  rw [model_apply hn hN (hu_meas hn N)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ∑ _i ∈ range n, 1/(4*n:ℝ) := by
      rw [sum_const,card_range,nsmul_eq_mul]; field_simp
    _ ≤ _ := sum_le_sum fun i hi => level_mass hn i
      ((atRadius_cont n hN i).measurable (hu_meas hn N)) (h i hi)

theorem moment_norm {f : Pair → ℝ} (hc : Continuous f) {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (h : (∫ x, ‖f x‖ ^ p) ≤ a ^ p) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ ENNReal.ofReal a := by
  have I : Integrable (fun x => ‖f x‖ ^ p) volume :=
    int_cont ((Real.continuous_rpow_const hp.le).comp hc.norm)
  apply (ENNReal.rpow_le_rpow_iff hp).mp
  rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,one_div,ENNReal.rpow_inv_rpow hp.ne',
    ENNReal.ofReal_rpow_of_nonneg ha hp.le]
  have H := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal I
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)] at H
  simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,ofReal_norm_eq_enorm] at H
  exact H

theorem U_scale (l : States) (a : ℝ) (p : ℂ × ℂ) : U (a • l) p = a * U l p := by
  simp [U,Complex.real_smul]

structure PositiveTest (k : ℕ) (μ : Measure Bidisk) where
  l : States
  real : realState l
  small : ‖l‖ ≤ w k
  pos : ∀ p : Bidisk, 0 ≤ U l p.val
  bound : ∃ T : ℝ, 0 ≤ T ∧ ∀ p : Bidisk, U l p.val ≤ T
  tiny : ∀ r ∈ Set.Ioo (0:ℝ) 1, eLpNorm (hs (U l) r) (ENNReal.ofReal ((k:ℝ)+1)) volume ≤ ENNReal.ofReal (w k)
  large : ∃ (R : ℝ) (s : Set Bidisk), 1 ≤ R ∧ (k:ℝ) ≤ R ^ gap k * (w k * (1/4)) ∧
    MeasurableSet s ∧ ENNReal.ofReal (1/4) ≤ μ s ∧ ∀ p ∈ s, R ≤ U l p.val

theorem positive_tests (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
      Nonempty (PositiveTest k (modelMeasure n hN)) := by
  have hw := wpos k
  have grow := (tendsto_rpow_atTop (gap_pos k)).atTop_mul_const
    (show 0 < w k * (1/4) by positivity)
  obtain ⟨R,hR,big⟩ := ((eventually_ge_atTop (1:ℝ)).and (grow.eventually (eventually_ge_atTop (k:ℝ)))).exists
  let t := 8 * R
  have ht : 0 < t := by unfold t; linarith
  let a := w k / t
  have ha : 0 < a := div_pos hw ht
  have he : 0 < min a (a^((k:ℝ)+1)) := by positivity
  filter_upwards [cap_small he,eventually_gt_atTop 0] with n H hn
  filter_upwards [H,hu_mass hn] with N h hm
  intro hN
  let v := capped hn N
  have hv := cap_range hn N
  have hs₀ : ∀ p : Bidisk, U (asState v) p.val ∈ Set.Icc (0:ℝ) 1 := poisson_range _ hv
  have ht' : t * a = w k := mul_div_cancel₀ _ ht.ne'
  refine ⟨⟨t • asState v,?_,?_,?_,⟨t,ht.le,?_⟩,?_,⟨R,huSet hn N,hR,big,hu_meas hn N,hm hN,?_⟩⟩⟩
  · intro f g e
    simp [Complex.real_smul,asState_real v f g e]
  · have hn' : ‖asState v‖ ≤ a := by
      apply (asState_norm v).trans
      simp_rw [show ∀ x, ‖v x‖ = v x from fun x => Real.norm_of_nonneg (hv x).1]
      exact (lt_min_iff.mp (h hn)).1.le
    refine (norm_smul_le t (asState v)).trans ?_
    rw [Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left hn' ht.le).trans_eq ht'
  · intro p
    rw [U_scale]
    exact mul_nonneg ht.le (hs₀ p).1
  · intro p
    rw [U_scale]
    exact mul_le_of_le_one_right ht.le (hs₀ p).2
  · intro r hr
    have H1 := (poisson_moment hr hv (show 1 ≤ (k:ℝ)+1 by simp)).trans (lt_min_iff.mp (h hn)).2.le
    have H2 := moment_norm (hs_cont hr (U_separate (asState_real v))) (by positivity : 0 < (k:ℝ)+1) ha.le H1
    have E : hs (U (t • asState v)) r = t • hs (U (asState v)) r := funext (fun x => U_scale _ _ _)
    rw [E,eLpNorm_const_smul,Real.enorm_of_nonneg ht.le]
    exact (mul_le_mul' le_rfl H2).trans_eq (by rw [← ENNReal.ofReal_mul ht.le,ht'])
  · intro p hp
    rw [U_scale]
    exact le_trans (show R ≤ t * (1/8) by unfold t; linarith) (mul_le_mul_of_nonneg_left hp ht.le)

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

abbrev Majorants (s : Family) := ∀ k, PositiveTest k (s k).μ
variable {s : Family} (b : Majorants s)
def fullState : States := ∑' k, (b k).l

theorem state_sum : Summable (fun k => (b k).l) :=
  Summable.of_norm_bounded w (summable_geometric_two' 1) (fun k => (b k).small)

theorem real_sum (g : C(Pair,ℂ)) :
    HasSum (fun k => ((b k).l g).re) ((fullState b) g).re :=
  ((state_sum b).hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ g)).mapL Complex.reCLM

theorem full_real : realState (fullState b) := by
  intro f g h
  rw [← (real_sum b f).tsum_eq,← (real_sum b g).tsum_eq]
  exact tsum_congr fun k => (b k).real f g h

theorem U_sum (p : ℂ × ℂ) : HasSum (fun k => U (b k).l p) (U (fullState b) p) :=
  real_sum b _

theorem full_le (k : ℕ) (p : Bidisk) : U (b k).l p.val ≤ U (fullState b) p.val := by
  have H := U_sum b p.val
  rw [← H.tsum_eq]
  exact H.summable.le_tsum k (fun j _ => (b j).pos p)

theorem full_diverges {q : ℝ} (hq : 0 < q) :
    (∫⁻ p : Bidisk, ‖U (fullState b) p.val‖ₑ ^ q ∂totalMeasure s) = ⊤ := by
  by_contra h
  obtain ⟨k,hk,hq'⟩ := ((ENNReal.tendsto_nat_nhds_top.eventually (lt_mem_nhds
    (lt_top_iff_ne_top.mpr h))).and (gap_lim.eventually (gt_mem_nhds hq))).exists
  obtain ⟨R,V,hR,hk',hV,hμ,hf⟩ := (b k).large
  have hn : 0 ≤ R := by linarith
  have hm : ENNReal.ofReal (w k*(1/4)) ≤ totalMeasure s V := by
    rw [totalMeasure,mix,Measure.sum_apply _ hV,ENNReal.ofReal_mul (wpos k).le]
    refine le_trans ?_ (ENNReal.le_tsum (f := fun i => (ENNReal.ofReal (w i) • (s i).μ) V) k)
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul' le_rfl hμ
  have low := ENNReal.ofReal_le_ofReal hk'
  rw [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (Real.rpow_nonneg hn _)] at low
  apply not_lt_of_ge _ hk
  refine low.trans ((mul_le_mul' le_rfl hm).trans ?_)
  rw [← lintegral_indicator_const hV]
  apply lintegral_mono
  intro p
  by_cases hp : p ∈ V
  · rw [Set.indicator_of_mem hp,← ENNReal.ofReal_rpow_of_nonneg hn (gap_pos k).le]
    apply le_trans (ENNReal.rpow_le_rpow_of_exponent_le
      (show 1 ≤ ENNReal.ofReal R by simpa using ENNReal.ofReal_le_ofReal hR) hq'.le)
    have H := (hf p hp).trans (full_le b k p)
    dsimp only
    rw [Real.enorm_of_nonneg (hn.trans H)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal H) hq.le
  · rw [Set.indicator_of_not_mem hp]
    exact bot_le

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {s : Family} (b : Majorants s)
theorem hbudget {p : ℝ} (hp : 0 < p) :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ k, 0 ≤ B k) ∧ ∀ k, ∀ r ∈ Set.Ioo (0:ℝ) 1,
      eLpNorm (hs (U (b k).l) r) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (B k) := by
  choose D hd H using fun k => (b k).bound
  let B (k : ℕ) := if p ≤ (k:ℝ)+1 then w k else D k
  have he : w =ᶠ[atTop] B := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p)] with k hk
    simp [B,show p ≤ (k:ℝ)+1 by linarith]
  have hw : Summable w := summable_geometric_two' 1
  refine ⟨B,hw.congr_atTop he,fun k => ?_,?_⟩
  · unfold B
    split
    · exact (wpos k).le
    · exact hd _
  intro k r hr
  have C := hs_cont hr (U_separate (b k).real)
  unfold B
  split
  · next h =>
      exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal h)
        C.aestronglyMeasurable).trans ((b k).tiny r hr)
  · apply moment_norm C hp (hd k)
    have hc : Continuous (fun t => ‖hs (U (b k).l) r t‖ ^ p) :=
      (Real.continuous_rpow_const hp.le).comp C.norm
    have H' (t : Pair) : ‖hs (U (b k).l) r t‖ ^ p ≤ D k ^ p := by
      change ‖U (b k).l (torusPoint hr t).val‖ ^ p ≤ _
      rw [Real.norm_of_nonneg ((b k).pos _)]
      exact Real.rpow_le_rpow ((b k).pos _) (H k _) hp.le
    simpa using integral_mono (μ := volume) (int_cont hc) (integrable_const _) H'

theorem hseries_means {p : ℝ} (h1 : 1 ≤ p) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ r ∈ Set.Ioo (0:ℝ) 1,
      eLpNorm (hs (U (fullState b)) r) (ENNReal.ofReal p) volume ≤ B := by
  obtain ⟨B,hB,hb,H⟩ := hbudget b (show 0 < p by linarith)
  refine ⟨ENNReal.ofReal (∑' k, B k),ENNReal.ofReal_lt_top,?_⟩
  intro r hr
  let u (k : ℕ) := hs (U (b k).l) r
  let S (n : ℕ) := ∑ k ∈ range n, u k
  have hm (k : ℕ) : AEStronglyMeasurable (u k) volume :=
    (hs_cont hr (U_separate (b k).real)).aestronglyMeasurable
  have hS (n : ℕ) : AEStronglyMeasurable (S n) volume := by
    change AEStronglyMeasurable (fun t => S n t) volume
    simpa only [S,sum_apply] using
      (show AEStronglyMeasurable (fun t => ∑ k ∈ range n, u k t) volume from
        (range n).aestronglyMeasurable_sum (fun k _ => hm k))
  have L (t : Pair) : Tendsto (fun n => S n t) atTop
      (𝓝 (hs (U (fullState b)) r t)) := by
    simp only [S,sum_apply]
    exact (U_sum b (torusPoint hr t).val).tendsto_sum_nat
  have he := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := volume) (p := ENNReal.ofReal p)
    hS _ (ae_of_all _ L)
  rw [ENNReal.ofReal_tsum_of_nonneg hb hB]
  refine he.trans (liminf_le_of_le (h := ?_))
  intro a h
  obtain ⟨n,hn⟩ := h.exists
  have H1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal h1
  exact hn.trans ((eLpNorm_sum_le (s := range n) (fun k _ => hm k) H1).trans
    ((sum_le_sum (fun k _ => H k r hr)).trans (ENNReal.sum_le_tsum _)))

def HarmonicAll (u : ℂ × ℂ → ℝ) : Prop :=
  separately u ∧ ∀ p : ℝ, 0 < p → ∃ B : ℝ, ∀ r ∈ Set.Ioo (0:ℝ) 1, (∫ x, ‖hs u r x‖ ^ p) ≤ B

theorem harmonic_means : HarmonicAll (U (fullState b)) := by
  let G := U (fullState b)
  have hg := U_separate (full_real b)
  refine ⟨hg,?_⟩
  intro p h0
  obtain ⟨B,hB,H⟩ := hseries_means b (le_max_left 1 p)
  refine ⟨(B^p).toReal,?_⟩
  intro r hr
  have C : Continuous (hs G r) := hs_cont hr hg
  have he := (eLpNorm_le_eLpNorm_of_exponent_le
    (ENNReal.ofReal_le_ofReal (le_max_right 1 p)) C.aestronglyMeasurable).trans (H r hr)
  have he' := ENNReal.rpow_le_rpow he h0.le
  rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h0.le,one_div,ENNReal.rpow_inv_rpow h0.ne'] at he'
  have I : Integrable (fun y => ‖hs G r y‖ ^ p) volume :=
    int_cont ((Real.continuous_rpow_const h0.le).comp C.norm)
  have IN : 0 ≤ ∫ y, ‖hs G r y‖ ^ p := integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  change (∫ y, ‖hs G r y‖ ^ p) ≤ _
  rw [← ENNReal.toReal_ofReal IN]
  apply ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg h0.le hB.ne)
  rw [ofReal_integral_eq_lintegral_ofReal I
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h0.le,ofReal_norm_eq_enorm]
  exact he'

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- The angular coordinates are measured in turns. Both arcs have length
twice the corresponding radial depth, with depth less than one half. -/
def boxes (V : Set Pair) : Set Bidisk :=
  {p | ∃ (x : Pair) (r s : ℝ), r ∈ Set.Ioo (1/2:ℝ) 1 ∧ s ∈ Set.Ioo (1/2:ℝ) 1 ∧
    p.val = (r*phase (x true),s*phase (x false)) ∧
    ∀ a b : ℝ, |a| ≤ 1-r → |b| ≤ 1-s →
      axes (x true + (a : UnitAddCircle)) (x false + (b : UnitAddCircle)) ∈ V}

theorem power_change (i : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (x : UnitAddCircle) (t : ℝ), (N:ℝ)^i * |t| ≤ (N:ℝ)⁻¹ →
      dist (phase (x + (t : UnitAddCircle)) ^ (N^i)) (phase x ^ (N^i)) < ε := by
  have C : Continuous (fun t : ℝ => phase (t : UnitAddCircle)) :=
    phase_cont.comp (AddCircle.continuous_mk' 1)
  obtain ⟨δ,hd,H⟩ := Metric.continuousAt_iff.mp (C.continuousAt (x := 0)) ε he
  have T : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [T.eventually (gt_mem_nhds hd)] with N hN
  intro x t ht
  have l : dist ((N^i) • t) (0:ℝ) < δ := by
    rw [dist_zero_right,nsmul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((N^i:ℕ):ℝ)),Nat.cast_pow]
    exact ht.trans_lt hN
  have hl := H l
  simp only [AddCircle.coe_zero,phase_zero,AddCircle.coe_nsmul,dist_eq_norm] at hl
  rw [← phase_multiple,← phase_multiple,smul_add,phase_add,dist_eq_norm,← mul_sub_one,
    norm_mul,phase_norm,one_mul]
  exact hl

theorem blade_change {n : ℕ} (hn : 0 < n) (i : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (x : UnitAddCircle) (t : ℝ), (N:ℝ)^i * |t| ≤ (N:ℝ)⁻¹ →
      dist (B n N (phase (x + (t : UnitAddCircle))) i) (B n N (phase x) i) < ε := by
  induction i generalizing ε with
  | zero => simpa [B] using power_change 0 he
  | succ i ih =>
    have H : ContinuousOn (mob (radius n)) disc := by
      simpa using (mob_deriv (radius_pos n).le (radius_lt hn) (norm_one (α := ℂ))).continuousOn
    obtain ⟨δ,hd,D⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous H) (ε/2) (half_pos he)
    filter_upwards [ih (half_pos he),power_change (i+1) hd,eventually_gt_atTop 0] with N h h' hN
    intro x t ht
    have H₀ : (N:ℝ)^i * |t| ≤ (N:ℝ)⁻¹ := by
      apply le_trans _ ht
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hN : (1:ℝ) ≤ N)
        (Nat.le_succ i)) (abs_nonneg _)
    let z := phase (x + (t:UnitAddCircle))
    let y := phase x
    let a := mob (radius n) (z ^ (N^(i+1)))
    let b := mob (radius n) (y ^ (N^(i+1)))
    have hu : ‖z ^ (N^(i+1))‖ = 1 := by simp [z]
    have hv : ‖y ^ (N^(i+1))‖ = 1 := by simp [y]
    have d : dist a b < ε/2 := D _ (by simp [disc,Metric.mem_closedBall,hu])
      _ (by simp [disc,Metric.mem_closedBall,hv]) (h' x t ht)
    have an : ‖a‖ = 1 := mob_norm (radius_pos n).le (radius_lt hn) hu
    change dist (B n N z i * a) (B n N y i * b) < ε
    refine lt_of_le_of_lt (dist_triangle _ (B n N y i * a) _) ?_
    have h₀ : dist (B n N z i) (B n N y i) < ε/2 := h x t H₀
    rw [dist_eq_norm,dist_eq_norm,← sub_mul,← mul_sub,norm_mul,norm_mul,an,
      B_unit hn N (show ‖y‖ = 1 from phase_norm _) i,mul_one,one_mul]
    rw [dist_eq_norm] at d h₀
    linarith

theorem depth (N i : ℕ) (hN : 0 < N) : (N:ℝ)^i * (1-rho N (i+1)) ≤ (N:ℝ)⁻¹ := by
  have h : 1 - rho N (i+1) ≤ 1 / (N:ℝ)^(i+1) := by
    unfold rho
    have he := Real.add_one_le_exp (-1 / (N:ℝ)^(i+1))
    rw [neg_div] at he ⊢
    linarith
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N:ℝ)^i)).trans_eq ?_
  rw [pow_succ]
  field_simp

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem radius_half {N : ℕ} (hN : 2 < N) (i : ℕ) : rho N (i+1) ∈ Set.Ioo (1/2:ℝ) 1 := by
  have hn : (2:ℝ) < N := by exact_mod_cast hN
  have hp : 0 < N := by omega
  have h := depth N i hp
  have G := mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith : 1 ≤ (N:ℝ)) (n := i))
    (sub_nonneg.mpr (rho_le N (i+1)))
  have he : (N:ℝ)⁻¹ < 1 / 2 := by rw [← one_div,div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact ⟨by linarith, rho_lt hp _⟩

theorem strip_boxes {n : ℕ} {δ : ℝ} (hd : 0 < δ) (hn : 12/δ < n) :
    ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N, ∀ i ∈ range n, ∀ x : Pair, 1/4 ≤ weight n N i x →
      atRadius n hN i x ∈ boxes (strips n N δ) := by
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n from lt_trans (by positivity) hn)
  have he : 0 < δ/3 := by positivity
  have H := (eventually_all_finset (range n)).mpr
    (fun i _ => (blade_change hn' i he).and (blade_change hn' (n-1-i) he))
  filter_upwards [H,eventually_gt_atTop 2] with N h hN'
  intro hN i hi x hx
  have hix := mem_range.mp hi
  have idx : n-i = n-1-i+1 := by omega
  have hxy : ‖B n N (phase (x true)) i - B n N (phase (x false)) (n-1-i)‖ < δ/3 := by
    by_contra! hfar
    have Hk := K_far hn' (B_unit hn' N (phase_norm (x true)) i).le
      (B_unit hn' N (phase_norm (x false)) (n-1-i)).le he hfar
    have hs : 2 / ((n:ℝ)*(δ/3)) < 1/2 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hd] at hn
      linarith
    unfold weight at hx
    nlinarith [Hk.trans_lt hs,norm_nonneg (K n (B n N (phase (x true)) i)
      (B n N (phase (x false)) (n-1-i)))]
  refine ⟨x,rho N (i+1),rho N (n-i),radius_half hN' i,by rw [idx]; exact radius_half hN' _,rfl,?_⟩
  intro a b ha hb
  have hl := (h i hi).1 (x true) a
    ((mul_le_mul_of_nonneg_left ha (by positivity)).trans (depth N i hN))
  rw [idx] at hb
  have hr := (h i hi).2 (x false) b
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans (depth N (n-1-i) hN))
  refine ⟨i,hix,?_⟩
  rw [← dist_eq_norm]
  apply lt_of_le_of_lt (dist_triangle4 _ (B n N (phase (x true)) i) (B n N (phase (x false)) (n-1-i)) _)
  rw [← dist_eq_norm] at hxy
  rw [dist_comm] at hr
  exact (add_lt_add (add_lt_add hl hxy) hr).trans_eq (by ring)

def Rich (ε : ℝ) (μ : Measure Bidisk) : Prop :=
  ∃ (V : Set Pair) (E : Set Bidisk), IsOpen V ∧ volume.real V < ε ∧
    MeasurableSet E ∧ E ⊆ boxes V ∧ ENNReal.ofReal (1/4) ≤ μ E

theorem open_tests {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N, Rich ε (modelMeasure n hN) := by
  obtain ⟨δ,hd,_,H⟩ := small_tests he
  filter_upwards [H,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (12/δ))] with n h hn hn'
  filter_upwards [h,strip_boxes hd hn'] with N hh hbox
  intro hN
  let E := ⋃ i ∈ range n, (atRadius n hN i) '' {x | 1/4 ≤ weight n N i x}
  have hm : MeasurableSet E := by
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ?_
    exact ((isClosed_le continuous_const (weight_cont hn N i)).isCompact.image
      (atRadius_cont n hN i)).measurableSet
  refine ⟨strips n N δ,E,strips_open hn _ _,hh.1,hm,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j,x,hx,rfl⟩ := Set.mem_iUnion.mp hi
    exact hbox hN i j x hx
  · rw [model_apply hn hN hm]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ∑ _i ∈ range n, 1/(4*n:ℝ) := by
        rw [sum_const,card_range,nsmul_eq_mul]; field_simp
      _ ≤ _ := sum_le_sum fun i hi => level_mass hn i
        ((atRadius_cont n hN i).measurable hm) (fun x hx =>
          Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,x,hx,rfl⟩⟩)

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def area (k : ℕ) : ℝ := w k * (1/4) / ((k:ℝ)+1)
def FailsOpen (ν : Measure Bidisk) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ V : Set Pair, IsOpen V ∧ ENNReal.ofReal C * volume V < ν (boxes V)

theorem fails_open (s : Family) (h : ∀ k, Rich (area k) (s k).μ) : FailsOpen (totalMeasure s) := by
  intro C hC
  obtain ⟨k,hk⟩ := exists_nat_gt C
  obtain ⟨V,E,ho,hv,he,hb,hμ⟩ := h k
  refine ⟨V,ho,?_⟩
  have hw := wpos k
  have low : ENNReal.ofReal (w k*(1/4)) ≤ totalMeasure s E := by
    rw [totalMeasure,mix,Measure.sum_apply _ he,ENNReal.ofReal_mul hw.le]
    refine le_trans ?_ (ENNReal.le_tsum (f := fun i => (ENNReal.ofReal (w i) • (s i).μ) E) k)
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul' le_rfl hμ
  apply lt_of_lt_of_le _ (low.trans (measure_mono hb))
  have HE : volume V = ENNReal.ofReal (volume.real V) :=
    (ENNReal.ofReal_toReal (measure_ne_top volume V)).symm
  rw [HE,← ENNReal.ofReal_mul hC.le,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  unfold area at hv
  rw [lt_div_iff₀ (by positivity)] at hv
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : C ≤ (k:ℝ)+1)
    (measureReal_nonneg)) (by rwa [mul_comm])

theorem common_tests (k : ℕ) :
    ∃ t : Stage k, Nonempty (PositiveTest k t.μ) ∧ Rich (area k) t.μ := by
  apply stages_with k (fun μ => Nonempty (PositiveTest k μ) ∧ Rich (area k) μ)
  have hw := wpos k
  have ha : 0 < area k := by unfold area; positivity
  filter_upwards [positive_tests k,open_tests ha] with n H G
  filter_upwards [H,G] with N h g
  exact fun hN => ⟨h hN,g hN⟩

theorem joint :
    ∃ (ν : Measure Bidisk) (G : ℂ × ℂ → ℂ) (u : ℂ × ℂ → ℝ), IsProbabilityMeasure ν ∧
      AllBelow G ∧
      (∀ g A, Bound 2 g A → eLpNorm (inside g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * A)) ∧
      (∀ m : ℕ, 0 < m → CompactEmbedding (2*m) ν) ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z, ‖inside G z‖ₑ ^ q ∂ν) = ⊤) ∧
      ¬ ProductSeries G ∧ HarmonicAll u ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z : Bidisk, ‖u z.val‖ₑ ^ q ∂ν) = ⊤) ∧
      FailsOpen ν := by
  choose s hs using common_tests
  let b : Majorants s := fun k => Classical.choice (hs k).1
  obtain ⟨x,hx⟩ := simultaneous s
  let ν := totalMeasure s
  let G := extension (combineSeries s x)
  have hm : Mixture ν := ⟨fun k => (s k).μ,rfl,fun k => ⟨(s k).model,(s k).square⟩⟩
  have he : SquareBound ν := fun v => mix_bound (fun k => (s k).μ) _ _ (fun k => (s k).square v)
  have H (g A) (hg : Bound 2 g A) := radial_two he hg
  have hdiv (q : ℝ) (hq : 0 < q) : (∫⁻ z, ‖inside G z‖ₑ ^ q ∂ν) = ⊤ := by
    have E : inside G = fun z => evalOne z (combineSeries s x) := funext (extension_eq _)
    rw [E]
    exact hx q hq
  refine ⟨ν,G,U (fullState b),mix_probability (fun k => (s k).μ) (fun k => (s k).prob),all_means s x,H,
    fun m h => compact_even hm he h,hdiv,?_,harmonic_means b,fun _ h => full_diverges b h,
    fails_open s (fun k => (hs k).2)⟩
  intro hw
  have hf := (memLp_one_iff_integrable.mpr (integrable_series H hw)).2
  have inf := hdiv 1 zero_lt_one
  simp only [ENNReal.rpow_one] at inf
  rw [eLpNorm_one_eq_lintegral_enorm,inf] at hf
  exact lt_irrefl _ hf

end Bidisc.Radial
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

abbrev Freq := Bool → ℤ
abbrev Tr := C(Pair,ℂ)
def freq (S : Set Freq) := Submodule.span ℂ (mFourier '' S)
def plus (b : Bool) : Set Freq := {a | 0 ≤ a b}
def minus (b : Bool) : Set Freq := {a | a b < 0}
def quadrant := plus true ∩ plus false

theorem freq_mul {S : Set Freq} (hc : ∀ a ∈ S, ∀ b ∈ S, a+b ∈ S)
    {f g : Tr} (hf : f ∈ freq S) (hg : g ∈ freq S) : f*g ∈ freq S := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a,ha,rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨b,hb,rfl⟩ := h
      exact Submodule.subset_span ⟨a+b,hc _ ha _ hb,ContinuousMap.ext (fun _ => mFourier_add)⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add f g _ _ u v => rw [mul_add]; exact Submodule.add_mem _ u v
    | smul c f _ u => rw [mul_smul_comm]; exact Submodule.smul_mem _ c u
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add f g _ _ u v => rw [add_mul]; exact Submodule.add_mem _ u v
  | smul c f _ u => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c u

theorem freq_split (b : Bool) {S : Set Freq} {f : Tr} (hf : f ∈ freq S) :
    ∃ g ∈ freq (S ∩ plus b), ∃ h ∈ freq (minus b), f = g + h := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a,ha,rfl⟩ := h
    rcases le_or_gt 0 (a b) with h|h
    · exact ⟨_,Submodule.subset_span ⟨a,⟨ha,h⟩,rfl⟩,0,Submodule.zero_mem _,(add_zero _).symm⟩
    · exact ⟨0,Submodule.zero_mem _,_,Submodule.subset_span ⟨a,h,rfl⟩,(zero_add _).symm⟩
  | zero => exact ⟨_,Submodule.zero_mem _,_,Submodule.zero_mem _,by simp⟩
  | add f g _ _ u v =>
    obtain ⟨a,ha,c,hc,rfl⟩ := u
    obtain ⟨d,hd,e,he,rfl⟩ := v
    exact ⟨_,Submodule.add_mem _ ha hd,_,Submodule.add_mem _ hc he,add_add_add_comm _ _ _ _⟩
  | smul c f _ u =>
    obtain ⟨a,ha,d,hd,rfl⟩ := u
    exact ⟨_,Submodule.smul_mem _ c ha,_,Submodule.smul_mem _ c hd,smul_add _ _ _⟩

theorem freq_orth {b : Bool} {g h : Tr} (hg : g ∈ freq (plus b)) (hh : h ∈ freq (minus b)) :
    (∫ x, g x * conj (h x)) = 0 := by
  have I (u v : Tr) : Integrable (fun x => u x * conj (v x)) := int_cont (u.continuous.mul (continuous_star.comp v.continuous))
  induction hg using Submodule.span_induction with
  | mem g he =>
    obtain ⟨a,ha,rfl⟩ := he
    induction hh using Submodule.span_induction with
    | mem h he =>
      obtain ⟨d,hd,rfl⟩ := he
      have ne : a + -d ≠ 0 := by
        intro e
        have := congrFun e b
        change a b + -(d b) = 0 at this
        exact (not_lt_of_ge (show 0 ≤ a b from ha)) (by have : d b < 0 := hd; omega)
      simp_rw [← mFourier_neg,← mFourier_add,mean_char,if_neg ne]
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [ContinuousMap.add_apply,map_add,mul_add]
      rw [integral_add (I (mFourier a) u) (I (mFourier a) v),hu,hv,add_zero]
    | smul c u _ hu =>
      simp only [ContinuousMap.smul_apply,smul_eq_mul,map_mul,mul_left_comm _ (conj c),
        integral_const_mul,hu,mul_zero]
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [ContinuousMap.add_apply,add_mul]
    rw [integral_add (I u h) (I v h),hu,hv,add_zero]
  | smul c u _ hu =>
    simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,hu,mul_zero]

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def moment (d : ℕ) (g : Tr) : ℝ := ∫ x, ‖g x‖^d

theorem positive_part {b : Bool} {g h : Tr} (hg : g ∈ freq (plus b)) (hh : h ∈ freq (minus b)) :
    moment 2 g ≤ moment 2 (g-h) := by
  have I : Integrable (fun x => g x * conj (h x)) :=
    int_cont (g.continuous.mul (continuous_star.comp h.continuous))
  have J : (∫ x, (g x * conj (h x)).re) = 0 := by
    change (∫ x, RCLike.re (g x * conj (h x))) = _
    rw [integral_re I,freq_orth hg hh]; simp
  have E (x : Pair) : ‖(g-h) x‖^2 =
      ‖g x‖^2 + ‖h x‖^2 - 2 * (g x * conj (h x)).re := by
    simp only [ContinuousMap.sub_apply,← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  have C (f : Tr) : Integrable (fun x => ‖f x‖^2) := int_cont (f.continuous.norm.pow 2)
  unfold moment
  simp_rw [E]
  have U : Integrable (fun x => ‖g x‖^2 + ‖h x‖^2) := (C g).add (C h)
  have W : Integrable (fun x => 2 * (g x * conj (h x)).re) := I.re.const_mul 2
  rw [integral_sub U W,integral_add (C g) (C h),
    integral_const_mul,J,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))

private theorem scalar_four (x y : ℂ) :
    ‖x^2-y^2‖^2 ≤ 1/2 * ‖x‖^4 + 34 * ‖x+y‖^4 := by
  have H : ‖x-y‖ ≤ 2*‖x‖ + ‖x+y‖ := by
    rw [show x-y=x+x-(x+y) by ring]
    exact (norm_sub_le _ _).trans (add_le_add_right (by simpa [two_mul] using norm_add_le x x) _)
  rw [sq_sub_sq,norm_mul,mul_pow]
  have E : ‖x-y‖^2 ≤ 8*‖x‖^2 + 2*‖x+y‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) H 2).trans (by nlinarith [sq_nonneg (2*‖x‖-‖x+y‖)])
  nlinarith [mul_le_mul_of_nonneg_left E (sq_nonneg ‖x+y‖),
    sq_nonneg (‖x‖^2-8*‖x+y‖^2)]

theorem riesz_four {b : Bool} {g h : Tr} (hg : g ∈ freq (plus b)) (hh : h ∈ freq (minus b)) :
    moment 4 g ≤ 68 * moment 4 (g+h) := by
  have u : g*g ∈ freq (plus b) := freq_mul (S := plus b) (fun _ h _ k => add_nonneg (show (0:ℤ) ≤ _ from h) k) hg hg
  have v : h*h ∈ freq (minus b) := freq_mul (S := minus b) (fun _ h _ k => add_neg (show _ < (0:ℤ) from h) k) hh hh
  have H := positive_part u v
  have E : moment 2 (g*g) = moment 4 g := by
    simp only [moment,ContinuousMap.mul_apply,norm_mul,mul_pow,← sq (‖g _‖^2),← pow_mul]
  have C (f : Tr) (i : ℕ) : Integrable (fun x => ‖f x‖^i) := int_cont (f.continuous.norm.pow i)
  have he := integral_mono (C (g*g-h*h) 2)
    (((C g 4).const_mul (1/2:ℝ)).add ((C (g+h) 4).const_mul 34))
    (fun x => by simpa only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,
      ContinuousMap.add_apply,← sq] using scalar_four (g x) (h x))
  simp only [Pi.add_apply] at he
  rw [integral_add ((C g 4).const_mul _) ((C (g+h) 4).const_mul _),
    integral_const_mul,integral_const_mul] at he
  rw [E] at H
  unfold moment at *
  linarith

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def transformAt (p : Bidisk) : Tr →L[ℂ] ℂ :=
  (pairingC (kernels.curry p)).comp (ContinuousMap.toLp 1 volume ℂ)

theorem transform_eq (p : Bidisk) (f : Tr) :
    transformAt p f = ∫ x, kernels (p,x) * f x := by
  change (∫ x, kernels (p,x) * ContinuousMap.toLp 1 volume ℂ f x) = _
  apply integral_congr_ae
  have E : ∀ᵐ x, ContinuousMap.toLp 1 volume ℂ f x = f x := ContinuousMap.coeFn_toLp volume f
  filter_upwards [E] with x hx
  rw [hx]

theorem transform_cont (f : Tr) : Continuous (fun p => transformAt p f) :=
  (pairing_cont (ContinuousMap.toLp 1 volume ℂ f)).comp kernels.curry.continuous

theorem cauchy_neg {a : ℂ} (ha : ‖a‖ < 1) {k : ℤ} (hk : k < 0) :
    (∫ t, cauchy a t * fourier k t) = 0 := by
  have E := negative (f := fun z => (1-conj a*z)⁻¹) (by
    apply DifferentiableOn.inv (by fun_prop)
    intro z hz
    refine norm_pos_iff.mp (one_sub_pos ?_)
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (disc_norm hz)).trans_lt ha) hk
  have J := congrArg (starRingEnd ℂ) E
  rw [← integral_conj] at J
  simpa [cauchy,fourier_neg,mul_comm] using J

theorem transform_char (p : Bidisk) (a : Freq) : transformAt p (mFourier a) =
    ∏ b, ∫ t, cauchy (pointCoord b p) t * fourier (a b) t := by
  rw [transform_eq,← integral_fintype_prod_eq_prod Bool (E := fun _ => UnitAddCircle)
    (fun b t => cauchy (pointCoord b p) t * fourier (a b) t)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [kernels,mFourier,ContinuousMap.coe_mk,Fintype.prod_bool,pointCoord,
    Bool.false_eq_true,if_false,if_true]
  ring

theorem transform_minus {b : Bool} (p : Bidisk) {f : Tr} (hf : f ∈ freq (minus b)) :
    transformAt p f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a,ha,rfl⟩ := h
    rw [transform_char]
    exact prod_eq_zero (mem_univ b) (cauchy_neg (point_lt b p) ha)
  | zero => rw [map_zero]
  | add _ _ _ _ u v => rw [map_add,u,v,add_zero]
  | smul _ _ _ u => rw [map_smul,u,smul_zero]

theorem transform_pos (p : Bidisk) {a : Freq} (ha : a ∈ quadrant) :
    transformAt p (mFourier a) = ∏ b, pointCoord b p ^ (a b).toNat := by
  rw [transform_char]
  apply prod_congr rfl
  intro b _
  have hb : 0 ≤ a b := by cases b; exact ha.2; exact ha.1
  have E (t : UnitAddCircle) : fourier (a b) t = phase t ^ (a b).toNat := by
    rw [← phase_multiple,← natCast_zsmul,Int.toNat_of_nonneg hb]
    rfl
  simp_rw [E]
  exact cauchy_power (point_lt b p) _

theorem transform_mul (p : Bidisk) {f g : Tr} (hf : f ∈ freq quadrant) (hg : g ∈ freq quadrant) :
    transformAt p (f*g) = transformAt p f * transformAt p g := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a,ha,rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨d,hd,rfl⟩ := h
      have n (b : Bool) : 0 ≤ a b ∧ 0 ≤ d b := by
        cases b; exact ⟨ha.2,hd.2⟩; exact ⟨ha.1,hd.1⟩
      have hsum : a+d ∈ quadrant := by
        have h (b : Bool) : 0 ≤ (a+d) b := add_nonneg (n b).1 (n b).2
        exact ⟨h true,h false⟩
      rw [show mFourier a * mFourier d = mFourier (a+d) from ContinuousMap.ext
        (fun _ => mFourier_add.symm),transform_pos p hsum,transform_pos p ha,transform_pos p hd,
        ← prod_mul_distrib]
      apply prod_congr rfl
      intro b _
      rw [← pow_add,Pi.add_apply,Int.toNat_add (n b).1 (n b).2]
    | zero => simp
    | add f g _ _ u v => rw [mul_add,map_add,map_add,u,v,mul_add]
    | smul c f _ u => rw [mul_smul_comm,map_smul,map_smul,u,mul_smul_comm]
  | zero => simp
  | add f g _ _ u v => rw [add_mul,map_add,map_add,u,v,add_mul]
  | smul c f _ u => rw [smul_mul_assoc,map_smul,map_smul,u,smul_mul_assoc]

theorem tr_lift {f : Tr} (hf : f ∈ freq quadrant) :
    ∃ v : H2, (∀ p, evalTwo v p = transformAt p f) ∧ ‖v‖^2 = moment 2 f := by
  let v : Lsq := ContinuousMap.toLp 2 volume ℂ f
  have hm : ContinuousMap.toLp 2 volume ℂ f ∈ H2sub := by
    induction hf using Submodule.span_induction with
    | mem g h =>
      obtain ⟨a,ha,rfl⟩ := h
      have E : mFourierLp 2 a = Analytic.mon (a true).toNat (a false).toNat := by
        have u : 0 ≤ a true := ha.1
        have w : 0 ≤ a false := ha.2
        unfold Analytic.mon
        congr 1
        funext b
        cases b <;> simp <;> omega
      change mFourierLp 2 a ∈ H2sub
      rw [E]
      exact (basis _ _).property
    | zero => simp
    | add _ _ _ _ u w => rw [map_add]; exact Submodule.add_mem _ u w
    | smul c _ _ u => rw [map_smul]; exact Submodule.smul_mem _ c u
  let g : H2 := ⟨v,hm⟩
  have ha : ∀ᵐ x, onT g x = f x := ContinuousMap.coeFn_toLp volume f
  refine ⟨g,fun p => ?_,?_⟩
  · rw [transform_eq]
    change (∫ x, kernels (p,x) * forget g x) = _
    apply integral_congr_ae
    filter_upwards [forget_ae g,ha] with x a b
    rw [a,b]
  · rw [norm_sq_T]
    apply integral_congr_ae
    filter_upwards [ha] with x a
    rw [a]

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem tr_project {f : Tr} (hf : f ∈ freq Set.univ) :
    ∃ g ∈ freq quadrant, (∀ p, transformAt p f = transformAt p g) ∧
      moment 2 g ≤ moment 2 f ∧ moment 4 g ≤ 68^2 * moment 4 f := by
  obtain ⟨a,ha,u,hu,rfl⟩ := freq_split true hf
  rw [Set.univ_inter] at ha
  obtain ⟨g,hg,v,hv,rfl⟩ := freq_split false ha
  have H : g ∈ freq (plus false) :=
    Submodule.span_mono (Set.image_mono Set.inter_subset_right) hg
  refine ⟨g,hg,fun p => ?_,?_,?_⟩
  · rw [map_add,map_add,transform_minus p hu,transform_minus p hv,add_zero,add_zero]
  · have L := positive_part H (Submodule.neg_mem _ hv)
    have R := positive_part ha (Submodule.neg_mem _ hu)
    rw [sub_neg_eq_add] at L R
    exact L.trans R
  · linarith [riesz_four H hv,riesz_four ha hu]

theorem tr_square {μ : Measure Bidisk} (hb : SquareBound μ)
    {f : Tr} (hf : f ∈ freq quadrant) :
    (∫⁻ p, ‖transformAt p f‖ₑ ^ (2:ℕ) ∂μ) ≤ ENNReal.ofReal (5532 * moment 2 f) := by
  obtain ⟨v,hv,he⟩ := tr_lift hf
  simp_rw [← hv,← he]
  rw [← power_norm (show 0 < (2:ℕ) by decide),Nat.cast_ofNat]
  apply (pow_le_pow_left' (hb v) 2).trans
  rw [← ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (by norm_num)]

theorem tr_endpoints {μ : Measure Bidisk} (hb : SquareBound μ)
    {f : Tr} (hf : f ∈ freq Set.univ) {d : ℕ} (hd : d=2 ∨ d=4) :
    (∫⁻ p, ‖transformAt p f‖ₑ ^ d ∂μ) ≤ ENNReal.ofReal (30000000 * moment d f) := by
  obtain ⟨g,hg,he,h₂,h₄⟩ := tr_project hf
  simp_rw [he]
  have nn (i : ℕ) : 0 ≤ moment i f := integral_nonneg (fun _ => by positivity)
  rcases hd with rfl|rfl
  · exact (tr_square hb hg).trans (ENNReal.ofReal_le_ofReal (by linarith [nn 2]))
  · have hc : g*g ∈ freq quadrant := by
      apply freq_mul _ hg hg
      intro a ha b hb
      exact ⟨add_nonneg (show 0 ≤ a true from ha.1) hb.1,add_nonneg (show 0 ≤ a false from ha.2) hb.2⟩
    have H := tr_square hb hc
    have E (p : Bidisk) : ‖transformAt p (g*g)‖ₑ ^ (2:ℕ) = ‖transformAt p g‖ₑ ^ (4:ℕ) := by
      rw [transform_mul p hg hg,← sq,enorm_pow,← pow_mul]
    have J : moment 2 (g*g) = moment 4 g := by
      simp only [moment,ContinuousMap.mul_apply,norm_mul,mul_pow,← sq (‖g _‖^2),← pow_mul]
    simp_rw [E,J] at H
    exact H.trans (ENNReal.ofReal_le_ofReal (by linarith [nn 4]))

theorem pass_limit {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ≥0∞} {g : X → ℝ≥0∞} {a : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hm : ∀ n, Measurable (f n)) (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (ha : ∀ n, (∫⁻ x, f n x ∂μ) ≤ a n) (hb : Tendsto a atTop (𝓝 b)) :
    (∫⁻ x, g x ∂μ) ≤ b := by
  have H := lintegral_liminf_le (μ := μ) hm
  simp_rw [fun x => (hl x).liminf_eq] at H
  exact H.trans ((liminf_le_liminf (Eventually.of_forall ha)).trans_eq hb.liminf_eq)

theorem moment_cont (d : ℕ) : Continuous (moment d) := by
  let V (f : Tr) : C(Pair,ℝ) := ⟨_,f.continuous.norm.pow d⟩
  have C : Continuous V := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun t : Tr × Pair => ‖t.1 t.2‖^d)
    exact continuous_eval.norm.pow d
  have E : moment d = fun f => ∫ x, ContinuousMap.toLp 1 volume ℝ (V f) x := by
    funext f
    exact integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 1) volume (V f)).symm
  rw [E]
  exact continuous_integral.comp ((ContinuousMap.toLp 1 volume ℝ).continuous.comp C)

theorem endpoints {μ : Measure Bidisk} (hb : SquareBound μ)
    (f : Tr) {d : ℕ} (hd : d=2 ∨ d=4) :
    (∫⁻ p, ‖transformAt p f‖ₑ ^ d ∂μ) ≤ ENNReal.ofReal (30000000 * moment d f) := by
  have he : f ∈ closure (freq Set.univ : Set Tr) := by
    change f ∈ (freq Set.univ).topologicalClosure
    rw [freq,Set.image_univ,span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨u,hu,h⟩ := mem_closure_iff_seq_limit.mp he
  refine pass_limit (f := fun n p => ‖transformAt p (u n)‖ₑ ^ d)
    (fun n => (transform_cont (u n)).measurable.enorm.pow_const _) (fun p => ?_)
    (fun n => tr_endpoints hb (hu n) hd) ?_
  · simpa only [ENNReal.rpow_natCast,Function.comp_def] using (((transformAt p).continuous.tendsto f).comp h).enorm.ennrpow_const (d:ℝ)
  · exact ENNReal.tendsto_ofReal ((((moment_cont d).tendsto f).comp h).const_mul _)

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def layer (t x : ℝ) := min (t^2*x^2) (x^4)
theorem layer_nn (t x : ℝ) : 0 ≤ layer t x :=
  le_min (by positivity) (by positivity)
theorem layer_cont (t : ℝ) : Continuous (layer t) :=
  (continuous_const.mul (continuous_id.pow 2)).min (continuous_id.pow 4)

theorem layer_add (t : ℝ) (x y : ℂ) :
    layer t ‖x+y‖ ≤ 16 * (t^2*‖x‖^2 + ‖y‖^4) := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · have H := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le x y).trans
      (show ‖x‖+‖y‖ ≤ 2*‖y‖ by linarith)) 4
    apply (min_le_right _ _).trans
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖x‖)]
  · have H := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le x y).trans
      (show ‖x‖+‖y‖ ≤ 2*‖x‖ by linarith)) 2
    apply (min_le_left _ _).trans
    nlinarith [mul_le_mul_of_nonneg_left H (sq_nonneg t),mul_nonneg (sq_nonneg t)
      (sq_nonneg ‖x‖),show 0 ≤ ‖y‖^4 by positivity]

theorem layer_split {t : ℝ} (ht : 0 < t) (f : Tr) :
    ∃ g h : Tr, f = g + h ∧ ∀ x, t^2 * ‖g x‖^2 ≤ layer t ‖f x‖ ∧
      ‖h x‖^4 ≤ layer t ‖f x‖ := by
  let g : Tr := ⟨fun x => (‖f x‖/(t+‖f x‖)) • f x,
    ((f.continuous.norm.div (continuous_const.add f.continuous.norm)
      (fun x => ne_of_gt (by positivity))).smul f.continuous)⟩
  let h : Tr := ⟨fun x => (t/(t+‖f x‖)) • f x,
    ((continuous_const.div (continuous_const.add f.continuous.norm)
      (fun x => ne_of_gt (by positivity))).smul f.continuous)⟩
  refine ⟨g,h,?_,fun x => ?_⟩
  · ext x : 1
    simp only [g,h,ContinuousMap.add_apply,ContinuousMap.coe_mk,← add_smul,← add_div,
      add_comm ‖f x‖ t,div_self (by positivity : t+‖f x‖ ≠ 0),one_smul]
  · have e : ‖g x‖ = ‖f x‖/(t+‖f x‖) * ‖f x‖ := by
      simp only [g,ContinuousMap.coe_mk,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖f x‖/(t+‖f x‖))]
    have a : ‖g x‖ ≤ ‖f x‖ := by
      rw [e]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))
    have b : ‖h x‖ = t/(t+‖f x‖) * ‖f x‖ := by
      simp only [h,ContinuousMap.coe_mk,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ t/(t+‖f x‖))]
    have c : ‖h x‖ ≤ ‖f x‖ := by
      rw [b]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr
        (le_add_of_nonneg_right (norm_nonneg _)))
    have d : ‖h x‖ ≤ t := by
      rw [b,div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have E : t*‖g x‖ = ‖h x‖*‖f x‖ := by rw [e,b]; ring
    constructor
    · refine le_min (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a 2) (sq_nonneg _)) ?_
      rw [← mul_pow,E,show ‖f x‖^4=(‖f x‖*‖f x‖)^2 by ring]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right c (norm_nonneg _)) _
    · refine le_min ?_ (pow_le_pow_left₀ (norm_nonneg _) c 4)
      rw [← mul_pow,show ‖h x‖^4=(‖h x‖*‖h x‖)^2 by ring]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul d c (norm_nonneg _) ht.le) _

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem layer_estimate {μ : Measure Bidisk} (hb : SquareBound μ)
    (f : Tr) {t : ℝ} (ht : 0 < t) :
    (∫⁻ p, ENNReal.ofReal (layer t ‖transformAt p f‖) ∂μ) ≤
      ENNReal.ofReal (960000000 * ∫ x, layer t ‖f x‖) := by
  obtain ⟨g,h,hf,H⟩ := layer_split ht f
  have I : Integrable (fun x => layer t ‖f x‖) :=
    int_cont ((layer_cont t).comp f.continuous.norm)
  have he : t^2 * moment 2 g ≤ ∫ x, layer t ‖f x‖ := by
    unfold moment
    rw [← integral_const_mul]
    exact integral_mono ((int_cont (g.continuous.norm.pow 2)).const_mul _) I (fun x => (H x).1)
  have he' : moment 4 h ≤ ∫ x, layer t ‖f x‖ :=
    integral_mono (int_cont (h.continuous.norm.pow 4)) I (fun x => (H x).2)
  have A := endpoints hb g (Or.inl (rfl : (2:ℕ)=2))
  have B := endpoints hb h (Or.inr (rfl : (4:ℕ)=4))
  have hm (u : Tr) (i : ℕ) : Measurable (fun p => ‖transformAt p u‖ₑ ^ i) :=
    (transform_cont u).measurable.enorm.pow_const _
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal 16 * (ENNReal.ofReal (t^2) * ‖transformAt p g‖ₑ^2 +
        ‖transformAt p h‖ₑ^4) ∂μ := by
      apply lintegral_mono
      intro p
      simp only [hf,map_add]
      apply (ENNReal.ofReal_le_ofReal (layer_add _ _ _)).trans
      rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,ofReal_norm_eq_enorm]
    _ ≤ ENNReal.ofReal 16 * (ENNReal.ofReal (t^2) * ENNReal.ofReal (30000000 * moment 2 g)
        + ENNReal.ofReal (30000000 * moment 4 h)) := by
      rw [lintegral_const_mul _ ((measurable_const.mul (hm g 2)).add (hm h 4)),
        lintegral_add_left (measurable_const.mul (hm g 2)),lintegral_const_mul _ (hm g 2)]
      exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl A) B)
    _ ≤ _ := by
      have n (u : Tr) (d : ℕ) : 0 ≤ moment d u := integral_nonneg (fun _ => by positivity)
      have ng := n g 2
      have := n h 4
      rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def ratio (p : ℝ) := (2:ℝ)^(p-2) / 4
def part (p : ℝ) (i : ℕ) (x : ℝ) := ratio p ^ i * layer (2^i) x
def geo (p : ℝ) := 1 / ((2:ℝ)^(p-2)-1) + 4 / (1-ratio p)

theorem ratio_pos (p : ℝ) : 0 < ratio p := by unfold ratio; positivity
theorem part_nn (p : ℝ) (i : ℕ) (x : ℝ) : 0 ≤ part p i x :=
  mul_nonneg (pow_nonneg (ratio_pos _).le _) (layer_nn _ _)
theorem dyadic_ratio {p : ℝ} (h : 2 < p) (h' : p < 4) :
    1 < (2:ℝ)^(p-2) ∧ ratio p < 1 := by
  constructor
  · exact Real.one_lt_rpow (by norm_num) (by linarith)
  · unfold ratio
    rw [div_lt_iff₀ (by norm_num),one_mul]
    convert Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (by linarith : p-2 < 2) using 1
    norm_num
theorem geo_pos {p : ℝ} (h : 2 < p) (h' : p < 4) : 0 < geo p := by
  obtain ⟨a,b⟩ := dyadic_ratio h h'
  exact add_pos (div_pos one_pos (sub_pos.mpr a)) (div_pos (by norm_num) (sub_pos.mpr b))

theorem ratio_eq (p : ℝ) (n : ℕ) :
    ratio p ^ n * ((2:ℝ)^n)^2 = ((2:ℝ)^(p-2))^n := by
  rw [← pow_mul,mul_comm n 2,pow_mul,← mul_pow,ratio]
  norm_num

theorem near_scale {p x : ℝ} (h : 2 < p) (h' : p < 4) (n : ℕ)
    (lo : 2^n ≤ x) (hi : x < 2^(n+1)) :
    ((2:ℝ)^(p-2))^n*x^2 ≤ x^p ∧ ratio p^n*x^4 ≤ 4*x^p ∧ x^p ≤ 4*part p n x := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) lo
  have e : x^p = x^(p-2)*x^2 := by
    conv_lhs => rw [show p=p-2+((2:ℕ):ℝ) by norm_num]
    rw [Real.rpow_add_natCast hx.ne']
  have eq (m : ℕ) : ((2:ℝ)^m)^(p-2) = ((2:ℝ)^(p-2))^m := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  have l := Real.rpow_le_rpow (by positivity) lo (by linarith : 0 ≤ p-2)
  have r := Real.rpow_le_rpow hx.le hi.le (by linarith : 0 ≤ p-2)
  rw [eq] at l
  rw [eq,pow_succ] at r
  have u := mul_le_mul_of_nonneg_right l (sq_nonneg x)
  rw [← e] at u
  refine ⟨u,?_,?_⟩
  · have H := pow_le_pow_left₀ hx.le hi.le 2
    rw [pow_succ (2:ℝ) n,mul_pow] at H
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg (pow_nonneg (ratio_pos p).le n) (sq_nonneg x))
    rw [← ratio_eq p n] at u
    linarith
  · have a := (dyadic_ratio h h').2
    have b : (2:ℝ)^(p-2) ≤ 4 := by unfold ratio at a; linarith
    have R := r.trans (mul_le_mul_of_nonneg_left b (by positivity))
    have L : ((2:ℝ)^n)^2*x^2 ≤ x^4 := by
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) lo 2) (sq_nonneg x)]
    rw [part,layer,min_eq_left L,← mul_assoc (ratio p ^ n),ratio_eq,e]
    linarith [mul_le_mul_of_nonneg_right R (sq_nonneg x)]

theorem part_sum {p : ℝ} (h : 2 < p) (h' : p < 4) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i ∈ range m, part p i x ≤ geo p * (1+x^p) := by
  let a := (2:ℝ)^(p-2)
  let b := ratio p
  let y := 1+x^p
  have ha : 1 < a := (dyadic_ratio h h').1
  have hb : b < 1 := (dyadic_ratio h h').2
  have hb' : 0 < b := ratio_pos _
  have hx' : 0 ≤ x^p := Real.rpow_nonneg hx _
  have hy : 0 ≤ y := by unfold y; positivity
  obtain ⟨n,hl,hr⟩ : ∃ n : ℕ, a^n*x^2 ≤ y ∧ b^n*x^4 ≤ 4*y := by
    rcases le_total 1 x with H|H
    · obtain ⟨n,u,v⟩ := exists_nat_pow_near H (by norm_num : (1:ℝ)<2)
      obtain ⟨l,r,_⟩ := near_scale h h' n u v
      exact ⟨n,l.trans (le_add_of_nonneg_left zero_le_one),r.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num))⟩
    · refine ⟨0,?_,?_⟩ <;> simp only [pow_zero,one_mul,y] <;>
        linarith [show x^2 ≤ 1 from pow_le_one₀ hx H,show x^4 ≤ 1 from pow_le_one₀ hx H]
  have A : (∑ i ∈ range n, a^i) * x^2 ≤ 1/(a-1)*y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    have E := congrArg (fun z => z*x^2) (geom_sum_mul a n)
    dsimp at E
    linarith [sq_nonneg x]
  have B : (∑ i ∈ range m, b^i) * (b^n*x^4) ≤ 4/(1-b)*y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    have E := congrArg (fun z => z*(b^n*x^4)) (geom_sum_mul b m)
    dsimp at E
    linarith [show 0 ≤ b^m * (b^n*x^4) by positivity]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left m n))
    (fun i _ _ => part_nn p i x))
  rw [sum_range_add,geo,add_mul]
  apply add_le_add
  · apply le_trans _ A
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    unfold part layer
    apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg hb'.le i)).trans
    rw [← mul_assoc,ratio_eq]
  · apply le_trans _ B
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    unfold part layer
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hb'.le (n+i))).trans
    rw [pow_add]
    change b^n*b^i*x^4 ≤ _
    exact le_of_eq (by ring)

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def pieces (p : ℝ) (i : ℕ) (x : ℂ) := ENNReal.ofReal (part p i ‖x‖)
theorem pieces_cont (p : ℝ) (i : ℕ) : Continuous (pieces p i) :=
  ENNReal.continuous_ofReal.comp (continuous_const.mul ((layer_cont _).comp continuous_norm))

theorem sum_pieces {p : ℝ} (h : 2 < p) (h' : p < 4) (x : ℂ) :
    ‖x‖ₑ ^ p ≤ 1 + ENNReal.ofReal 4 * ∑' i, pieces p i x := by
  have hp : 0 ≤ p := by linarith
  rw [← ofReal_norm_eq_enorm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
  rcases le_total ‖x‖ 1 with u|u
  · have H := ENNReal.ofReal_le_ofReal (Real.rpow_le_one (norm_nonneg _) u hp)
    rw [ENNReal.ofReal_one] at H
    exact H.trans (le_add_of_nonneg_right bot_le)
  obtain ⟨i,a,b⟩ := exists_nat_pow_near u (by norm_num : (1:ℝ)<2)
  have H := ENNReal.ofReal_le_ofReal (near_scale h h' i a b).2.2
  rw [ENNReal.ofReal_mul (by norm_num)] at H
  exact H.trans ((mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun j => pieces p j x) i)).trans
    (le_add_of_nonneg_left bot_le))

theorem part_integral {μ : Measure Bidisk} (hb : SquareBound μ)
    (f : Tr) (p : ℝ) (i : ℕ) :
    (∫⁻ z, pieces p i (transformAt z f) ∂μ) ≤
      ENNReal.ofReal (960000000 * ∫ x, part p i ‖f x‖) := by
  have H := layer_estimate hb f (show (0:ℝ) < 2^i by positivity)
  have u := pow_nonneg (ratio_pos p).le i
  simp only [pieces,part,ENNReal.ofReal_mul u]
  have hm : Measurable (fun z => ENNReal.ofReal (layer (2^i) ‖transformAt z f‖)) :=
    (ENNReal.continuous_ofReal.comp ((layer_cont _).comp (transform_cont f).norm)).measurable
  rw [lintegral_const_mul _ hm,integral_const_mul]
  apply (mul_le_mul' le_rfl H).trans
  rw [← ENNReal.ofReal_mul u,mul_left_comm]

theorem sum_integral {μ : Measure Bidisk} (hb : SquareBound μ)
    {p : ℝ} (h : 2 < p) (h' : p < 4) (f : Tr) (hf : (∫ x, ‖f x‖ ^ p) ≤ 1) :
    (∑' i, ∫⁻ z, pieces p i (transformAt z f) ∂μ) ≤
      ENNReal.ofReal (960000000 * (geo p * 2)) := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro m
  have C (i : ℕ) : Continuous (fun x => part p i ‖f x‖) :=
    continuous_const.mul ((layer_cont _).comp f.continuous.norm)
  have hp : 0 < p := by linarith
  have I : Integrable (fun x => ‖f x‖ ^ p) :=
    int_cont (f.continuous.norm.rpow_const (fun _ => Or.inr hp.le))
  have J (i : ℕ) : 0 ≤ ∫ x, part p i ‖f x‖ := integral_nonneg (fun _ => part_nn _ _ _)
  apply (sum_le_sum (fun i _ => part_integral hb f p i)).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by norm_num) (J i)),← mul_sum,
    ← integral_finset_sum _ (fun i _ => int_cont (C i))]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have K : Integrable (fun x => 1 + ‖f x‖ ^ p) := (integrable_const _).add I
  apply (integral_mono (integrable_finset_sum _ (fun i _ => int_cont (C i)))
    (K.const_mul (geo p)) (fun x => part_sum h h' m (norm_nonneg (f x)))).trans
  rw [integral_const_mul,integral_add (integrable_const _) I,integral_const,
    measureReal_univ_eq_one,one_smul]
  exact mul_le_mul_of_nonneg_left (by linarith) (geo_pos h h').le

def boundMid (p : ℝ) : ℝ≥0∞ :=
  1 + ENNReal.ofReal 4 * ENNReal.ofReal (960000000 * (geo p * 2))

theorem interpolate_transform {μ : Measure Bidisk} [IsProbabilityMeasure μ] (hb : SquareBound μ)
    {p : ℝ} (h : 2 < p) (h' : p < 4) (f : Tr) (hf : (∫ x, ‖f x‖ ^ p) ≤ 1) :
    (∫⁻ z, ‖transformAt z f‖ₑ ^ p ∂μ) ≤ boundMid p := by
  have hm (i : ℕ) : Measurable (fun z => pieces p i (transformAt z f)) := ((pieces_cont p i).comp (transform_cont f)).measurable
  refine (lintegral_mono (μ := μ) (fun z => sum_pieces h h' (transformAt z f))).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul _ (Measurable.ennreal_tsum hm),
    lintegral_tsum (fun i => (hm i).aemeasurable)]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (sum_integral hb h h' f hf))

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def UnitMean (p : ℝ) (g : ℂ × ℂ → ℂ) : Prop :=
  Hol g ∧ ∀ r ∈ Set.Ioo (0:ℝ) 1, (∫ x, ‖slice g r x‖ ^ p) ≤ 1

theorem uniform_transform {p : ℝ} (h : 2 ≤ p) (h' : p < 4) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (μ : Measure Bidisk), IsProbabilityMeasure μ → SquareBound μ →
    ∀ f : Tr, (∫ x, ‖f x‖ ^ p) ≤ 1 → (∫⁻ z, ‖transformAt z f‖ₑ ^ p ∂μ) ≤ B := by
  rcases h.eq_or_lt with rfl|u
  · refine ⟨ENNReal.ofReal 30000000,ENNReal.ofReal_ne_top,fun μ _ hb f hf => ?_⟩
    simp only [Real.rpow_two] at hf
    simp only [ENNReal.rpow_two]
    exact (endpoints hb f (Or.inl rfl)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (by norm_num) hf))
  · refine ⟨boundMid p,?_,fun μ _ hb f hf => interpolate_transform hb u h' f hf⟩
    unfold boundMid
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

theorem uniform_middle {p : ℝ} (h : 2 ≤ p) (h' : p < 4) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (μ : Measure Bidisk), IsProbabilityMeasure μ → SquareBound μ →
    ∀ g, UnitMean p g → (∫⁻ z, ‖inside g z‖ₑ ^ p ∂μ) ≤ B := by
  obtain ⟨B,hB,H⟩ := uniform_transform h h'
  refine ⟨B,hB,fun μ hμ hb g hg => ?_⟩
  obtain ⟨r,_,hr,lim⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 by norm_num)
  let f (n : ℕ) : Tr := ⟨slice g (r n),slice_cont hg.1 (hr n)⟩
  have E (z : Bidisk) : Tendsto (fun n => transformAt z (f n)) atTop (𝓝 (inside g z)) := by
    have e (n : ℕ) : transformAt z (f n) = g (r n*z.val.1,r n*z.val.2) :=
      (transform_eq z (f n)).trans (slice_formula hg.1 (hr n) z)
    simp_rw [e]
    have L : Tendsto (fun n => ((r n:ℂ)*z.val.1,(r n:ℂ)*z.val.2)) atTop (𝓝 z.val) := by
      have l := Complex.continuous_ofReal.continuousAt.tendsto.comp lim
      simpa [Function.comp_def] using (l.mul_const z.val.1).prodMk_nhds (l.mul_const z.val.2)
    exact (hg.1.continuousOn z.val z.property).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨L,Eventually.of_forall (fun n =>
        ⟨scaled_lt (hr n).1.le (hr n).2 z.property.1.le,scaled_lt (hr n).1.le (hr n).2 z.property.2.le⟩)⟩)
  exact pass_limit (f := fun n z => ‖transformAt z (f n)‖ₑ ^ p)
    (fun n => ENNReal.continuous_rpow_const.measurable.comp (transform_cont (f n)).measurable.enorm)
    (fun z => (E z).enorm.ennrpow_const p) (fun n => H μ hμ hb (f n) (hg.2 _ (hr n))) tendsto_const_nhds

theorem divide_range {p : ℝ} (hp : 2 ≤ p) :
    ∃ (m : ℕ) (q : ℝ), 2 ≤ q ∧ q < 4 ∧ p = (m:ℝ)*q := by
  let m := ⌊p/2⌋₊
  have l : (m:ℝ) ≤ p/2 := Nat.floor_le (by linarith)
  have r : p/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  have u : (0:ℝ) < m := by linarith
  refine ⟨m,p/m,(le_div_iff₀ u).mpr (by linarith),(div_lt_iff₀ u).mpr (by linarith),?_⟩
  rw [mul_div_cancel₀ _ u.ne']

theorem uniform_real {p : ℝ} (hp : 2 ≤ p) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (μ : Measure Bidisk), IsProbabilityMeasure μ → SquareBound μ →
    ∀ g, UnitMean p g → eLpNorm (inside g) (ENNReal.ofReal p) μ ≤ B := by
  obtain ⟨m,q,hq,hq',e⟩ := divide_range hp
  obtain ⟨B,hB,H⟩ := uniform_middle hq hq'
  have h : 0 < p := by linarith
  refine ⟨B^(1/p),ENNReal.rpow_ne_top_of_nonneg (by positivity) hB,fun μ hμ hb g hg => ?_⟩
  have he : UnitMean q (fun z => g z^m) := by
    refine ⟨hg.1.pow m,fun r hr => ?_⟩
    have u := hg.2 r hr
    rw [e] at u
    simpa only [slice,norm_pow,Real.rpow_natCast_mul (norm_nonneg _)] using u
  have H' := H μ hμ hb _ he
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h.le]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  rw [e]
  simpa only [inside,enorm_pow,ENNReal.rpow_natCast_mul] using H'

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem real_power_norm {p : ℝ} (hp : 0 < p) (ν : Measure Bidisk) (u : Bidisk → ℂ) :
    eLpNorm u (ENNReal.ofReal p) ν ^ p = ∫⁻ x, ‖u x‖ₑ ^ p ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,one_div,ENNReal.rpow_inv_rpow hp.ne']

theorem mix_real_power {p : ℝ} (hp : 0 < p) (μ : ℕ → Measure Bidisk) (u : Bidisk → ℂ) :
    eLpNorm u (ENNReal.ofReal p) (mix μ) ^ p =
      ∑' k, ENNReal.ofReal (w k) * (eLpNorm u (ENNReal.ofReal p) (μ k) ^ p) := by
  simp_rw [real_power_norm hp,mix,lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul]

theorem mix_real_limit {p : ℝ} (hp : 0 < p) (μ : ℕ → Measure Bidisk) (u : ℕ → Bidisk → ℂ)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (h : ∀ j k, eLpNorm (u j) (ENNReal.ofReal p) (μ k) ≤ B)
    (L : ∀ k, Tendsto (fun j => eLpNorm (u j) (ENNReal.ofReal p) (μ k) ^ p) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (u j) (ENNReal.ofReal p) (mix μ)) atTop (𝓝 0) := by
  let q := ENNReal.ofReal p
  have H := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := fun j k => ENNReal.ofReal (w k) * (eLpNorm (u j) q (μ k) ^ p)) (f := fun _ => 0)
    (fun k => ENNReal.ofReal (w k) * B^p) (fun _ => measurable_of_countable _)
    (fun j => Eventually.of_forall (fun k => mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (h j k) hp.le)))
    (by rw [lintegral_count,ENNReal.tsum_mul_right,wsum,one_mul]; exact ENNReal.rpow_ne_top_of_nonneg hp.le hB)
    (by
      apply ae_of_all
      intro k
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (w k)) (L k)
        (Or.inr ENNReal.ofReal_ne_top))
  simp only [q,lintegral_count,← mix_real_power hp,tsum_zero] at H
  have H' := H.ennrpow_const p⁻¹
  simp only [ENNReal.rpow_rpow_inv hp.ne',ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)] at H'
  exact H'

theorem model_real_limit {μ : Measure Bidisk} (hμ : Model μ)
    {p : ℝ} (hp : 0 < p) {u : ℕ → Bidisk → ℂ} (hu : ∀ j, Continuous (u j))
    {b : Bidisk → ℝ} (hb : Continuous b) (h : ∀ j z, ‖u j z‖ ≤ b z)
    (L : ∀ z, Tendsto (fun j => u j z) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (u j) (ENNReal.ofReal p) μ ^ p) atTop (𝓝 0) := by
  let F (j : ℕ) (z : Bidisk) : ℂ := ↑(‖u j z‖ ^ (p/2))
  have hq : 0 < p/2 := by positivity
  have H (j : ℕ) : eLpNorm (u j) (ENNReal.ofReal p) μ ^ p = eLpNorm (F j) 2 μ ^ (2:ℕ) := by
    have H' := power_norm (show 0 < (2:ℕ) by decide) μ (F j)
    rw [Nat.cast_ofNat] at H'
    rw [H',real_power_norm hp]
    apply lintegral_congr
    intro z
    have e : ‖F j z‖ = ‖u j z‖ ^ (p/2) := by
      simp only [F,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm,e,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,← ENNReal.rpow_two,
      ← ENNReal.rpow_mul,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp_rw [H]
  have C := Real.continuous_rpow_const hq.le
  apply model_limit hμ (fun j => Complex.continuous_ofReal.comp (C.comp (hu j).norm))
    (b := fun z => b z ^ (p/2)) (C.comp hb)
  · intro j z
    change ‖F j z‖ ≤ _
    simp only [F,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (h j z) hq.le
  · intro z
    simpa [Function.comp_def,Real.zero_rpow hq.ne'] using
      (Complex.continuous_ofReal.tendsto _).comp ((C.tendsto _).comp (L z).norm)

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem lower_real {p : ℝ} (hp : 2 ≤ p) {g : ℂ × ℂ → ℂ}
    (hg : UnitMean p g) : Bound 2 g 2 := by
  refine ⟨hg.1,by norm_num,fun r hr => ?_⟩
  have c := (slice_cont hg.1 hr).norm
  have E (x : Pair) : ‖slice g r x‖^2 ≤ 1 + ‖slice g r x‖^p := by
    rcases le_total ‖slice g r x‖ 1 with h|h
    · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · rw [← Real.rpow_two]
      exact (Real.rpow_le_rpow_of_exponent_le h hp).trans (le_add_of_nonneg_left zero_le_one)
  have hc := (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp c
  have he := integral_mono (μ := volume) (int_cont (c.pow 2)) (int_cont (continuous_const.add hc)) E
  have I : Integrable (fun x => ‖slice g r x‖^p) := int_cont hc
  change (∫ x, ‖slice g r x‖^2) ≤ ∫ x, 1 + ‖slice g r x‖^p at he
  rw [integral_add (integrable_const _) I,integral_const,measureReal_univ_eq_one,one_smul] at he
  linarith [hg.2 r hr]

def CompactReal (p : ℝ) (ν : Measure Bidisk) : Prop :=
  (∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g, UnitMean p g → eLpNorm (inside g) (ENNReal.ofReal p) ν ≤ B) ∧
  ∀ g : ℕ → ℂ × ℂ → ℂ, (∀ n, UnitMean p (g n)) →
    ∃ (φ : ℕ → ℕ) (v : Bidisk → ℂ), StrictMono φ ∧ MemLp v (ENNReal.ofReal p) ν ∧
      Tendsto (fun n => eLpNorm (inside (g (φ n)) - v) (ENNReal.ofReal p) ν) atTop (𝓝 0)

theorem compact_real {ν : Measure Bidisk} [IsProbabilityMeasure ν]
    (mixing : Mixture ν) (emb : SquareBound ν) {p : ℝ} (hp : 2 ≤ p) : CompactReal p ν := by
  obtain ⟨B,hB,H⟩ := uniform_real hp
  refine ⟨⟨B,hB,H ν inferInstance emb⟩,?_⟩
  intro g hg
  obtain ⟨φ,v,hφ,hv,bv,L⟩ := normal_family
    (fun n => point_control (lower_real hp (hg n)))
  let u (j : ℕ) := inside (g (φ j))
  have C (j : ℕ) : Continuous (u j) := cont_inside (hg _).1
  have K (j : ℕ) : Controlled (u j) := point_control (lower_real hp (hg _))
  have hvb (ρ : Measure Bidisk) (pr : IsProbabilityMeasure ρ) (hρ : SquareBound ρ) :
      eLpNorm v (ENNReal.ofReal p) ρ ≤ B := by
    have H' := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := ρ) (p := ENNReal.ofReal p)
      (fun j => (C j).aestronglyMeasurable) v (ae_of_all _ L)
    refine H'.trans (liminf_le_of_le (h := ?_))
    intro b hb
    obtain ⟨j,hj⟩ := hb.exists
    exact hj.trans (H ρ pr hρ _ (hg _))
  refine ⟨φ,v,hφ,⟨hv.aestronglyMeasurable,(hvb _ inferInstance emb).trans_lt
    (lt_top_iff_ne_top.mpr hB)⟩,?_⟩
  obtain ⟨μ,rfl,hμ⟩ := mixing
  have pr (k : ℕ) : IsProbabilityMeasure (μ k) := by
    obtain ⟨n,N,hN,hn,e⟩ := (hμ k).1
    rw [e]
    exact model_prob hn hN
  have pos : 0 < p := by linarith
  apply mix_real_limit pos μ (fun j => u j - v)
    (B := B + B) (ENNReal.add_ne_top.mpr ⟨hB,hB⟩)
  · intro j k
    have h : 1 ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (eLpNorm_sub_le (C j).aestronglyMeasurable hv.aestronglyMeasurable h).trans
      (add_le_add (H _ (pr k) (hμ k).2 _ (hg _)) (hvb _ (pr k) (hμ k).2))
  · intro k
    apply model_real_limit (hμ k).1 pos (fun j => (C j).sub hv)
      (b := fun z => ‖kernels.curry z‖ * 2 + ‖kernels.curry z‖ * 2) (by fun_prop)
    · intro j z
      exact (norm_sub_le _ _).trans (add_le_add ((K j).1 z) (bv.1 z))
    · intro z
      simpa only [sub_self] using (L z).sub_const (v z)

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem slice_bound {g : ℂ × ℂ → ℂ} {A r : ℝ} (hg : Bound 2 g A) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    eLpNorm (slice g r) 2 volume ≤ ENNReal.ofReal A := by
  obtain ⟨v,hv,_⟩ := slice_lift hg.1 hr
  have H : ‖v‖^2 ≤ A^2 := by
    rw [norm_sq_T]
    refine le_trans (le_of_eq ?_) (hg.2.2 _ hr)
    apply integral_congr_ae
    filter_upwards [hv] with x he
    rw [he]
  have h : ‖v‖ ≤ A := by nlinarith [hg.2.1]
  rw [← eLpNorm_congr_ae hv]
  change eLpNorm v.val 2 volume ≤ _
  apply le_trans _ (ENNReal.ofReal_le_ofReal h)
  change _ ≤ ENNReal.ofReal ‖v.val‖
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

theorem product_dilation {g h : ℂ × ℂ → ℂ} {A B r : ℝ} (hg : Bound 2 g A) (hh : Bound 2 h B)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) : ∃ f : H1, ‖f‖ ≤ A*B ∧
      ∀ z : Bidisk, evalOne z f = g (r*z.val.1,r*z.val.2)*h (r*z.val.1,r*z.val.2) := by
  obtain ⟨v,hv,he⟩ := slice_lift (hg.1.mul hh.1) hr
  refine ⟨inject v,?_,he⟩
  have E : eLpNorm (forget v) 1 volume ≤ ENNReal.ofReal (A*B) := by
    rw [eLpNorm_congr_ae (forget_ae v),eLpNorm_congr_ae hv,ENNReal.ofReal_mul hg.2.1]
    exact (eLpNorm_smul_le_mul_eLpNorm
      (slice_cont hh.1 hr).aestronglyMeasurable (slice_cont hg.1 hr).aestronglyMeasurable).trans
      (mul_le_mul' (slice_bound hg hr) (slice_bound hh hr))
  change ‖forget v‖ ≤ _
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top E).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hg.2.1 hh.2.1))

theorem series_dilation {F : ℂ × ℂ → ℂ} (hw : ProductSeries F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Ioo (0:ℝ) 1, ∃ f : H1, ‖f‖ ≤ M ∧
      ∀ z : Bidisk, F (r*z.val.1,r*z.val.2) = extension f z.val := by
  obtain ⟨g,h,A,B,hb,hs,hlim⟩ := hw
  refine ⟨∑' k, A k*B k,tsum_nonneg (fun k => mul_nonneg (hb k).1.2.1 (hb k).2.2.1),?_⟩
  intro r hr
  choose v hv he using fun k => product_dilation (hb k).1 (hb k).2 hr
  have H := Summable.of_norm_bounded _ hs hv
  have N : Summable (fun k => ‖v k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hv hs
  refine ⟨∑' k, v k,(norm_tsum_le_tsum_norm N).trans (N.tsum_le_tsum hv hs),?_⟩
  intro z
  have mem : ((r:ℂ)*z.val.1,(r:ℂ)*z.val.2) ∈ domain :=
    ⟨scaled_lt hr.1.le hr.2 z.property.1.le,scaled_lt hr.1.le hr.2 z.property.2.le⟩
  rw [extension_eq]
  apply tendsto_nhds_unique (hlim _ mem)
  simpa only [Function.comp_def,map_sum,he] using
    ((evalOne z).continuous.tendsto (∑' k,v k)).comp H.hasSum.tendsto_sum_nat

theorem series_hardy {F : ℂ × ℂ → ℂ} (hw : ProductSeries F) : ∃ M, Bound 1 F M := by
  obtain ⟨M,hM,H⟩ := series_dilation hw
  refine ⟨M,?_,hM,?_⟩
  · intro z hz
    obtain ⟨r,hr,h1⟩ := exists_between (max_lt hz.1 hz.2)
    have h0 := lt_of_le_of_lt (le_trans (norm_nonneg _) (le_max_left _ _)) hr
    obtain ⟨f,_,he⟩ := H r ⟨h0,h1⟩
    let d (w : ℂ × ℂ) := (w.1/(r:ℂ),w.2/(r:ℂ))
    have D : Differentiable ℂ d := by unfold d; fun_prop
    have mem : d z ∈ domain := by
      change ‖z.1/(r:ℂ)‖ < 1 ∧ ‖z.2/(r:ℂ)‖ < 1
      simpa only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0,
        div_lt_one h0] using (max_lt_iff.mp hr)
    have op : IsOpen domain := (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
    have U := ((hol_extension f).differentiableAt (op.mem_nhds mem)).comp z (D z)
    apply DifferentiableAt.differentiableWithinAt
    apply U.congr_of_eventuallyEq
    filter_upwards [(D.continuous.tendsto z).eventually (op.mem_nhds mem)] with w hw
    have e := he ⟨d w,hw⟩
    simpa only [d,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0.ne'),Function.comp_apply] using e
  · intro t ht
    obtain ⟨r,hr,h1⟩ := exists_between ht.2
    have h0 := ht.1.trans hr
    obtain ⟨f,hf,he⟩ := H r ⟨h0,h1⟩
    have u : t/r ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos ht.1 h0,(div_lt_one h0).mpr hr⟩
    have e : slice F t = slice (extension f) (t/r) := by
      funext x
      simpa only [torusPoint,slice,Complex.ofReal_div,← mul_assoc,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0.ne')] using he (torusPoint u x)
    simp only [e,pow_one]
    exact (radial_one f u).trans hf

end Bidisc.Radial
end

noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def WeakInclusion (ν : Measure Bidisk) : Prop :=
  {F | ProductSeries F} ⊆ {F | (∃ M, Bound 1 F M) ∧ Integrable (inside F) ν} ∧
  {F | (∃ M, Bound 1 F M) ∧ Integrable (inside F) ν} ⊂ {F | ∃ M, Bound 1 F M}

theorem inclusion {ν : Measure Bidisk} {G : ℂ × ℂ → ℂ}
    (emb : ∀ g A, Bound 2 g A → eLpNorm (inside g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * A))
    (hg : AllBelow G) (bad : (∫⁻ z, ‖inside G z‖ₑ ^ (1:ℝ) ∂ν) = ⊤) : WeakInclusion ν := by
  refine ⟨fun _ h => ⟨series_hardy h,integrable_series emb h⟩,fun _ h => h.1,?_⟩
  obtain ⟨B,hB⟩ := hg.2 1 zero_lt_one (by norm_num)
  have he : Bound 1 G (max B 0) := by
    refine ⟨hg.1,le_max_right _ _,fun r hr => ?_⟩
    simpa only [Real.rpow_one,pow_one] using (hB r hr).trans (le_max_left B 0)
  intro sub
  have H := (memLp_one_iff_integrable.mpr (sub (show ∃ M, Bound 1 G M from ⟨_,he⟩)).2).2
  simp only [ENNReal.rpow_one] at bad
  rw [eLpNorm_one_eq_lintegral_enorm,bad] at H
  exact lt_irrefl _ H

theorem theorem_one :
    ∃ (ν : Measure Bidisk) (G : ℂ × ℂ → ℂ) (u : ℂ × ℂ → ℝ), IsProbabilityMeasure ν ∧
      AllBelow G ∧
      (∀ g A, Bound 2 g A → eLpNorm (inside g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * A)) ∧
      (∀ p : ℝ, 2 ≤ p → CompactReal p ν) ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z, ‖inside G z‖ₑ ^ q ∂ν) = ⊤) ∧
      ¬ ProductSeries G ∧ HarmonicAll u ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z : Bidisk, ‖u z.val‖ₑ ^ q ∂ν) = ⊤) ∧
      FailsOpen ν ∧ WeakInclusion ν := by
  choose s hs using common_tests
  let b : Majorants s := fun k => Classical.choice (hs k).1
  obtain ⟨x,hx⟩ := simultaneous s
  let ν := totalMeasure s
  let G := extension (combineSeries s x)
  have hm : Mixture ν := ⟨fun k => (s k).μ,rfl,fun k => ⟨(s k).model,(s k).square⟩⟩
  have he : SquareBound ν := fun v => mix_bound (fun k => (s k).μ) _ _ (fun k => (s k).square v)
  have H (g A) (hg : Bound 2 g A) := radial_two he hg
  have hdiv (q : ℝ) (hq : 0 < q) : (∫⁻ z, ‖inside G z‖ₑ ^ q ∂ν) = ⊤ := by
    have E : inside G = fun z => evalOne z (combineSeries s x) := funext (extension_eq _)
    rw [E]
    exact hx q hq
  haveI prob : IsProbabilityMeasure ν := mix_probability (fun k => (s k).μ) (fun k => (s k).prob)
  have hall : AllBelow G := all_means s x
  have hw := inclusion H hall (hdiv 1 zero_lt_one)
  refine ⟨ν,G,U (fullState b),prob,hall,H,fun _ hp => compact_real hm he hp,hdiv,?_,
    harmonic_means b,fun _ h => full_diverges b h,fails_open s (fun k => (hs k).2),hw⟩
  intro h
  have hf := (memLp_one_iff_integrable.mpr (integrable_series H h)).2
  have inf := hdiv 1 zero_lt_one
  simp only [ENNReal.rpow_one] at inf
  rw [eLpNorm_one_eq_lintegral_enorm,inf] at hf
  exact lt_irrefl _ hf

end Bidisc.Radial
end

/-! Formulate the assertion again, directly in terms of Mathlib Lp,
Fourier monomials, and the Cauchy integral. The statement of the last
theorem uses neither the project's Hardy spaces nor its evaluation maps. -/
noncomputable section
namespace Review
open MeasureTheory UnitAddTorus AddCircle Filter Topology
open scoped ENNReal ComplexConjugate
open scoped Bidisc.Angles
attribute [local instance] Real.fact_zero_lt_one

abbrev Torus := Bool → UnitAddCircle
abbrev Disk2 := ↥({p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} : Set (ℂ × ℂ))
abbrev Boundary (r : ℝ≥0∞) := Lp ℂ r (volume : Measure Torus)

def analytic (r : ℝ≥0∞) [Fact (1 ≤ r)] : Submodule ℂ (Boundary r) :=
  (Submodule.span ℂ (Set.range (fun p : ℕ × ℕ =>
    mFourierLp r (fun b : Bool => if b then (p.1:ℤ) else (p.2:ℤ))))).topologicalClosure

def value {r : ℝ≥0∞} (f : Boundary r) (p : Disk2) :=
  ∫ t : Torus, (1 - p.val.1 * conj ((t true).toCircle : ℂ))⁻¹ *
    (1 - p.val.2 * conj ((t false).toCircle : ℂ))⁻¹ * f t

open Bidisc.Analytic

theorem one : H1sub = analytic 1 := by
  have E (p : ℕ × ℕ) : forget (basis p.1 p.2) =
      mFourierLp 1 (fun b : Bool => if b then (p.1:ℤ) else (p.2:ℤ)) := by
    apply Lp.ext
    let a : Bool → ℤ := fun b => if b then (p.1:ℤ) else (p.2:ℤ)
    filter_upwards [forget_ae (basis p.1 p.2),coeFn_mFourierLp 2 a,coeFn_mFourierLp 1 a] with x h h₂ h₁
    exact h.trans (h₂.trans h₁.symm)
  rw [H1_description]
  simp only [E,analytic]

theorem two : H2sub = analytic 2 := rfl
theorem agreement (f : H2) (p : Disk2) : evalTwo f p = value f.val p := by
  change (∫ x, kernels (p,x) * forget f x) = _
  apply integral_congr_ae
  filter_upwards [forget_ae f] with x hx
  rw [hx]
  rfl

theorem statement :
    ∃ f : Boundary 1, f ∈ analytic 1 ∧
      ¬ ∃ g h : ℕ → Boundary 2, (∀ k, g k ∈ analytic 2 ∧ h k ∈ analytic 2) ∧
        Summable (fun k => ‖g k‖ * ‖h k‖) ∧
        ∀ p : Disk2, Tendsto (fun m => ∑ k ∈ Finset.range m, value (g k) p * value (h k) p)
          atTop (𝓝 (value f p)) := by
  obtain ⟨f,hf⟩ := weak_factorization_fails
  refine ⟨f.val,one ▸ f.property,?_⟩
  rintro ⟨g,h,hmem,hs,eq⟩
  refine hf ⟨fun k => ⟨g k,(hmem k).1⟩,fun k => ⟨h k,(hmem k).2⟩,hs,?_⟩
  intro p
  simp only [agreement]
  exact eq p

end Review
end

/-! A direct statement for joint holomorphy and radial integrals. -/
noncomputable section
namespace Review
open MeasureTheory Filter Topology
open scoped ENNReal Bidisc.Angles
attribute [local instance] Real.fact_zero_lt_one

abbrev D := {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}

def hardy (q : ℕ) (g : ℂ × ℂ → ℂ) (M : ℝ) : Prop :=
  DifferentiableOn ℂ g D ∧ 0 ≤ M ∧ ∀ r ∈ Set.Ioo (0:ℝ) 1,
    (∫ t : Torus, ‖g ((r:ℂ) * (t true).toCircle,(r:ℂ) * (t false).toCircle)‖ ^ q) ≤ M ^ q

theorem radial :
    ∃ (ν : Measure Disk2) (F : ℂ × ℂ → ℂ), IsProbabilityMeasure ν ∧
      (∃ M, hardy 1 F M) ∧
      (∀ g A, hardy 2 g A → eLpNorm (fun z : Disk2 => g z.val) 2 ν ≤
        ENNReal.ofReal (Real.sqrt 5532 * A)) ∧
      (∀ m : ℕ, 0 < m → ∀ g : ℕ → ℂ × ℂ → ℂ, (∀ n, hardy (2*m) (g n) 1) →
        ∃ (φ : ℕ → ℕ) (v : Disk2 → ℂ), StrictMono φ ∧ MemLp v (↑(2*m:ℕ)) ν ∧
          Tendsto (fun n => eLpNorm (fun z : Disk2 => g (φ n) z.val - v z)
            (↑(2*m:ℕ)) ν) atTop (𝓝 0)) ∧
      ¬ Integrable (fun z : Disk2 => F z.val) ν ∧
      ¬ ∃ (g h : ℕ → ℂ × ℂ → ℂ) (A B : ℕ → ℝ),
        (∀ k, hardy 2 (g k) (A k) ∧ hardy 2 (h k) (B k)) ∧
        Summable (fun k => A k * B k) ∧
        ∀ z ∈ D, Tendsto (fun n => ∑ k ∈ Finset.range n, g k z * h k z) atTop (𝓝 (F z)) := by
  obtain ⟨ν,F,hν,hF,emb,hc,hbad,hw⟩ := Bidisc.Radial.compact_separation
  exact ⟨ν,F,hν,hF,emb,fun m hm => (hc m hm).2,hbad,hw⟩

def harmonic (u : ℂ → ℝ) : Prop :=
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z : ℂ | ‖z‖ < 1} ∧ ∀ z : ℂ, ‖z‖ < 1 → u z = (g z).re

def tents (V : Set Torus) : Set Disk2 :=
  {p | ∃ (x : Torus) (r s : ℝ), r ∈ Set.Ioo (1/2:ℝ) 1 ∧ s ∈ Set.Ioo (1/2:ℝ) 1 ∧
    p.val = ((r:ℂ)*(x true).toCircle,(s:ℂ)*(x false).toCircle) ∧
    ∀ a b : ℝ, |a| ≤ 1-r → |b| ≤ 1-s →
      (fun i : Bool => if i then x true + (a : UnitAddCircle) else x false + (b : UnitAddCircle)) ∈ V}

theorem joint :
    ∃ (ν : Measure Disk2) (G : ℂ × ℂ → ℂ) (u : ℂ × ℂ → ℝ), IsProbabilityMeasure ν ∧
      (DifferentiableOn ℂ G D ∧ ∀ p : ℝ, 0 < p → p < 2 → ∃ B : ℝ, ∀ r ∈ Set.Ioo (0:ℝ) 1,
        (∫ t : Torus, ‖G ((r:ℂ) * (t true).toCircle,(r:ℂ) * (t false).toCircle)‖ ^ p) ≤ B) ∧
      (∀ g A, hardy 2 g A → eLpNorm (fun z : Disk2 => g z.val) 2 ν ≤
        ENNReal.ofReal (Real.sqrt 5532 * A)) ∧
      (∀ m : ℕ, 0 < m → ∀ g : ℕ → ℂ × ℂ → ℂ, (∀ n, hardy (2*m) (g n) 1) →
        ∃ (φ : ℕ → ℕ) (v : Disk2 → ℂ), StrictMono φ ∧ MemLp v (↑(2*m:ℕ)) ν ∧
          Tendsto (fun n => eLpNorm (fun z : Disk2 => g (φ n) z.val - v z)
            (↑(2*m:ℕ)) ν) atTop (𝓝 0)) ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z : Disk2, ‖G z.val‖ₑ ^ q ∂ν) = ⊤) ∧
      (¬ ∃ (g h : ℕ → ℂ × ℂ → ℂ) (A B : ℕ → ℝ),
        (∀ k, hardy 2 (g k) (A k) ∧ hardy 2 (h k) (B k)) ∧
        Summable (fun k => A k * B k) ∧
        ∀ z ∈ D, Tendsto (fun n => ∑ k ∈ Finset.range n, g k z * h k z) atTop (𝓝 (G z))) ∧
      ((ContinuousOn u D ∧ (∀ w : ℂ, ‖w‖ < 1 → harmonic (fun z => u (z,w))) ∧
        (∀ z : ℂ, ‖z‖ < 1 → harmonic (fun w => u (z,w)))) ∧
       ∀ p : ℝ, 0 < p → ∃ B : ℝ, ∀ r ∈ Set.Ioo (0:ℝ) 1,
        (∫ t : Torus, ‖u ((r:ℂ) * (t true).toCircle,(r:ℂ) * (t false).toCircle)‖ ^ p) ≤ B) ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z : Disk2, ‖u z.val‖ₑ ^ q ∂ν) = ⊤) ∧
      (∀ C : ℝ, 0 < C → ∃ V : Set Torus, IsOpen V ∧ ENNReal.ofReal C * volume V < ν (tents V)) := by
  obtain ⟨ν,G,u,hν,hG,emb,hc,hbad,hw,hu,hu',hv⟩ := Bidisc.Radial.joint
  exact ⟨ν,G,u,hν,hG,emb,fun m hm => (hc m hm).2,hbad,hw,hu,hu',hv⟩

/-! Theorem 1 and the weak product corollary, with real exponents. -/
def unitBall (p : ℝ) (g : ℂ × ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g D ∧ ∀ r ∈ Set.Ioo (0:ℝ) 1,
    (∫ t : Torus, ‖g ((r:ℂ) * (t true).toCircle,(r:ℂ) * (t false).toCircle)‖ ^ p) ≤ 1

def productSpace : Set (ℂ × ℂ → ℂ) :=
  {F | ∃ (g h : ℕ → ℂ × ℂ → ℂ) (A B : ℕ → ℝ),
    (∀ k, hardy 2 (g k) (A k) ∧ hardy 2 (h k) (B k)) ∧
    Summable (fun k => A k * B k) ∧
    ∀ z ∈ D, Tendsto (fun n => ∑ k ∈ Finset.range n, g k z * h k z) atTop (𝓝 (F z))}

theorem theorem_one :
    ∃ (ν : Measure Disk2) (G : ℂ × ℂ → ℂ) (u : ℂ × ℂ → ℝ), IsProbabilityMeasure ν ∧
      (DifferentiableOn ℂ G D ∧ ∀ p : ℝ, 0 < p → p < 2 → ∃ B : ℝ, ∀ r ∈ Set.Ioo (0:ℝ) 1,
        (∫ t : Torus, ‖G ((r:ℂ) * (t true).toCircle,(r:ℂ) * (t false).toCircle)‖ ^ p) ≤ B) ∧
      (∀ g A, hardy 2 g A → eLpNorm (fun z : Disk2 => g z.val) 2 ν ≤
        ENNReal.ofReal (Real.sqrt 5532 * A)) ∧
      (∀ p : ℝ, 2 ≤ p →
        (∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g, unitBall p g →
          eLpNorm (fun z : Disk2 => g z.val) (ENNReal.ofReal p) ν ≤ B) ∧
        ∀ g : ℕ → ℂ × ℂ → ℂ, (∀ n, unitBall p (g n)) →
          ∃ (φ : ℕ → ℕ) (v : Disk2 → ℂ), StrictMono φ ∧ MemLp v (ENNReal.ofReal p) ν ∧
            Tendsto (fun n => eLpNorm (fun z : Disk2 => g (φ n) z.val - v z)
              (ENNReal.ofReal p) ν) atTop (𝓝 0)) ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z : Disk2, ‖G z.val‖ₑ ^ q ∂ν) = ⊤) ∧
      G ∉ productSpace ∧
      ((ContinuousOn u D ∧ (∀ w : ℂ, ‖w‖ < 1 → harmonic (fun z => u (z,w))) ∧
        (∀ z : ℂ, ‖z‖ < 1 → harmonic (fun w => u (z,w)))) ∧
       ∀ p : ℝ, 0 < p → ∃ B : ℝ, ∀ r ∈ Set.Ioo (0:ℝ) 1,
        (∫ t : Torus, ‖u ((r:ℂ) * (t true).toCircle,(r:ℂ) * (t false).toCircle)‖ ^ p) ≤ B) ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z : Disk2, ‖u z.val‖ₑ ^ q ∂ν) = ⊤) ∧
      (∀ C : ℝ, 0 < C → ∃ V : Set Torus, IsOpen V ∧ ENNReal.ofReal C * volume V < ν (tents V)) ∧
      (productSpace ⊆ {F | (∃ M, hardy 1 F M) ∧ Integrable (fun z : Disk2 => F z.val) ν} ∧
        {F | (∃ M, hardy 1 F M) ∧ Integrable (fun z : Disk2 => F z.val) ν} ⊂
        {F | ∃ M, hardy 1 F M}) := by
  obtain ⟨ν,G,u,hν,hG,emb,hc,hbad,hw,hu,hu',hv,hinc⟩ := Bidisc.Radial.theorem_one
  exact ⟨ν,G,u,hν,hG,emb,hc,hbad,hw,hu,hu',hv,hinc⟩

end Review
end

/-! ## MainEmbedding -/

noncomputable section
namespace V34
open MeasureTheory Review
open scoped ENNReal Bidisc.Angles
attribute [local instance] Real.fact_zero_lt_one

def harmonicTwo (u : ℂ × ℂ → ℝ) : Prop :=
  ContinuousOn u D ∧ (∀ w : ℂ, ‖w‖ < 1 → harmonic (fun z => u (z,w))) ∧
    (∀ z : ℂ, ‖z‖ < 1 → harmonic (fun w => u (z,w))) ∧
    ∃ B : ℝ, ∀ r ∈ Set.Ioo (0:ℝ) 1,
      (∫ t : Torus, ‖u ((r:ℂ) * (t true).toCircle,(r:ℂ) * (t false).toCircle)‖ ^ 2) ≤ B

theorem embedding :
    ∃ (ν : Measure Disk2) (G : ℂ × ℂ → ℂ) (u : ℂ × ℂ → ℝ), IsProbabilityMeasure ν ∧
      (∀ g A, hardy 2 g A → eLpNorm (fun z : Disk2 => g z.val) 2 ν ≤
        ENNReal.ofReal (Real.sqrt 5532 * A)) ∧
      (∃ M, hardy 1 G M) ∧ harmonicTwo u ∧
      (∫⁻ z : Disk2, ‖G z.val‖ₑ ∂ν) = ⊤ ∧ (∫⁻ z : Disk2, ‖u z.val‖ₑ ^ 2 ∂ν) = ⊤ ∧
      G ∉ productSpace := by
  obtain ⟨ν,G,u,hν,hG,emb,_,hbad,hw,hu,hu',_⟩ := Review.theorem_one
  obtain ⟨B,hB⟩ := hG.2 1 (by norm_num) (by norm_num)
  refine ⟨ν,G,u,hν,emb,⟨max B 0,hG.1,le_max_right _ _,?_⟩,
    ⟨hu.1.1,hu.1.2.1,hu.1.2.2,?_⟩,?_,?_,hw⟩
  · intro r hr
    simpa using (hB r hr).trans (le_max_left B 0)
  · simpa [Real.rpow_two] using hu.2 2 (by norm_num)
  · simpa using hbad 1 (by norm_num)
  · simpa [ENNReal.rpow_two] using hu' 2 (by norm_num)

theorem weak_factorization : ∃ G, (∃ M, hardy 1 G M) ∧ G ∉ productSpace := by
  obtain ⟨_,G,_,_,_,hG,_,_,_,h⟩ := embedding
  exact ⟨G,hG,h⟩

end V34
end

/-! ## Multiply -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def times (m : ℕ) (c : ℕ → ℕ → ℂ) (g : H2) : H2 :=
  ∑ i ∈ range m, ∑ j ∈ range m, c i j • ((axis true^i) ((axis false^j) g))

theorem times_eq {X : Type} {L : Filter X} {z : Bool → X → ℂ} {e : H2 → X → ℂ}
    (h : Reads L z e) (m : ℕ) (c : ℕ → ℕ → ℂ) (g : H2) :
    ∀ᶠ x in L, e (times m c g) x = e (polynomial m c) x * e g x := by
  let v (i j : ℕ) := (axis true^i) ((axis false^j) g)
  have E (i : ℕ) : ∀ᶠ x in L, e (∑ j ∈ range m, c i j • v i j) x =
      ∑ j ∈ range m, c i j * (z true x^i*z false x^j) * e g x := by
    filter_upwards [h.sum (range m) (fun j => c i j • v i j),
      (eventually_all_finset (range m)).mpr (fun j _ =>
        (h.scale (c i j) (v i j)).and ((Reads.power _ _ (h.shift true) i ((axis false^j) g)).and
          (Reads.power _ _ (h.shift false) j g)))] with x he ha
    rw [he]
    apply sum_congr rfl
    intro j hj
    rw [(ha j hj).1]
    unfold v
    rw [(ha j hj).2.1,(ha j hj).2.2]
    ring
  filter_upwards [h.sum (range m) (fun i => ∑ j ∈ range m, c i j • v i j),
    (eventually_all_finset (range m)).mpr (fun i _ => E i),h.poly m c] with x he ha hp
  rw [hp,series,sum_mul]
  exact he.trans (sum_congr rfl (fun i hi => by rw [ha i hi,sum_mul]))

theorem product_lift (f : H2) (hf : f ∈ finitePoly) (g : H2) :
    ∃ v : H2, (∀ᵐ t, onT v t = onT f t * onT g t) ∧
      ∀ p, evalTwo v p = evalTwo f p * evalTwo g p := by
  change ∀ᶠ m : ℕ in atTop, ∃ c, f = polynomial m c at hf
  obtain ⟨m,c,rfl⟩ := hf.exists
  exact ⟨times m c g,times_eq torus_reads m c g,eventually_top.mp (times_eq disk_reads m c g)⟩

theorem inner_formula (b f : H2) :
    ⟪b,f⟫_ℂ = ∫ t, onT f t * conj (onT b t) := by
  change ⟪b.val,f.val⟫_ℂ = _
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ (fun _ => RCLike.inner_apply _ _))

def HankelBound (b : H2) : Prop :=
  ∃ C : ℝ, ∀ f ∈ finitePoly, ∀ g : H2,
    ‖∫ t, onT f t * onT g t * conj (onT b t)‖ ≤ C * ‖f‖ * ‖g‖

def Symbol (b : H2) : Prop :=
  ∃ (φ : Pair → ℂ) (M : ℝ), AEStronglyMeasurable φ volume ∧ (∀ᵐ t, ‖φ t‖ ≤ M) ∧
    ∀ f ∈ finitePoly, ⟪b,f⟫_ℂ = ∫ t, onT f t * conj (φ t)

end Bidisc.Merged
end

/-! ## Axis -/

/-!
Multiplying a Hankel symbol by either coordinate preserves boundedness. This lets
us restrict the bidisc symbol problem to Fourier modes with *both* indices positive.
-/
noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

private def transverse (d : Bool) (k : ℕ) := if d then basis 0 k else basis k 0

private def edge (d : Bool) := Submodule.span ℂ (Set.range (transverse d))

private theorem edge_mem (d : Bool) (k : ℕ) : transverse d k ∈ edge d :=
  Submodule.subset_span (Set.mem_range_self k)

private theorem edge_finite (d : Bool) : edge d ≤ finitePoly := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  cases d <;> exact finite_basis _ _

private theorem edge_ortho {d : Bool} (b : H2) {f : H2} (hf : f ∈ edge d) :
    ⟪f,axis d b⟫_ℂ = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    cases d
    · exact first_w k _
    · exact first_z k _
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_left,hx,hy,zero_add]
  | smul _ _ _ hx => rw [inner_smul_left,hx,mul_zero]

private theorem split_edge (d : Bool) {f : H2} (hf : f ∈ finitePoly) :
    ∃ a ∈ edge d, ∃ u ∈ finitePoly, f = a + axis d u := by
  let V := edge d ⊔ finitePoly.map (axis d).toLinearMap
  have B (i j : ℕ) : basis i j ∈ V := by
    refine Submodule.mem_sup.mpr ?_
    cases d
    · cases j with
      | zero => exact ⟨basis i 0,edge_mem false i,0,Submodule.zero_mem _,add_zero _⟩
      | succ j =>
        refine ⟨0,Submodule.zero_mem _,_,⟨basis i j,finite_basis _ _,rfl⟩,?_⟩
        exact (zero_add _).trans (axis_w i j)
    · cases i with
      | zero => exact ⟨basis 0 j,edge_mem true j,0,Submodule.zero_mem _,add_zero _⟩
      | succ i =>
        refine ⟨0,Submodule.zero_mem _,_,⟨basis i j,finite_basis _ _,rfl⟩,?_⟩
        exact (zero_add _).trans (axis_z i j)
  have hv : f ∈ V := by
    change ∀ᶠ m : ℕ in atTop, ∃ c, f = polynomial m c at hf
    obtain ⟨m,c,rfl⟩ := hf.exists
    rw [polynomial_eq]
    exact V.sum_mem fun i _ => V.sum_mem fun j _ => V.smul_mem _ (B i j)
  obtain ⟨a,ha,_,⟨u,hu,rfl⟩,h⟩ := Submodule.mem_sup.mp hv
  exact ⟨a,ha,u,hu,h.symm⟩

private theorem split_norm {d : Bool} {a : H2} (ha : a ∈ edge d) (u : H2) :
    ‖a‖ ≤ ‖a + axis d u‖ ∧ ‖u‖ ≤ ‖a + axis d u‖ := by
  have h := norm_add_sq (𝕜 := ℂ) a (axis d u)
  rw [edge_ortho u ha,map_zero,(axis d).norm_map] at h
  constructor <;> nlinarith [sq_nonneg ‖a‖,sq_nonneg ‖u‖,norm_nonneg (a + axis d u)]

private def edge_product (d : Bool) (f g : H2) : Prop :=
  ∃ h ∈ edge d, ∀ᵐ t, onT h t = onT f t * onT g t

private theorem edge_ind {d : Bool} {f g : H2} (hf : f ∈ edge d)
    (base : ∀ i, edge_product d (transverse d i) g) : edge_product d f g := by
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨i,rfl⟩ := hf; exact base i
  | zero =>
    refine ⟨0,(edge d).zero_mem,?_⟩
    filter_upwards [torus_reads.zero] with t ht
    rw [ht,zero_mul]
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,hx⟩ := hx
    obtain ⟨v,hv,hy⟩ := hy
    refine ⟨u+v,(edge d).add_mem hu hv,?_⟩
    filter_upwards [torus_reads.add u v,torus_reads.add x y,hx,hy] with t h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,add_mul]
  | smul c x _ hx =>
    obtain ⟨u,hu,hx⟩ := hx
    refine ⟨c • u,(edge d).smul_mem _ hu,?_⟩
    filter_upwards [torus_reads.scale c u,torus_reads.scale c x,hx] with t h₁ h₂ h₃
    rw [h₁,h₂,h₃,mul_assoc]

private theorem edge_mul {d : Bool} {f g : H2} (hf : f ∈ edge d) (hg : g ∈ edge d) :
    edge_product d f g := by
  apply edge_ind hf
  intro i
  have H : edge_product d g (transverse d i) := by
    apply edge_ind hg
    intro j
    refine ⟨_,edge_mem d (j+i),?_⟩
    cases d
    · filter_upwards [torus_reads.mono (j+i) 0,
        torus_reads.mono j 0,torus_reads.mono i 0] with t h h₁ h₂
      simp [transverse,h,h₁,h₂,pow_add]
    · filter_upwards [torus_reads.mono 0 (j+i),torus_reads.mono 0 j,
        torus_reads.mono 0 i] with t h h₁ h₂
      simp [transverse,h,h₁,h₂,pow_add]
  obtain ⟨v,hv,h⟩ := H
  exact ⟨v,hv,h.mono (fun _ ht => ht.trans (mul_comm _ _))⟩

private theorem form_eq (b f g v : H2) (h : ∀ᵐ t, onT v t = onT f t * onT g t) :
    (∫ t, onT f t * onT g t * conj (onT b t)) = ⟪b,v⟫_ℂ := by
  rw [inner_formula]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

/-- For f = a + zu and g = c + zv, the form for zb is the sum of the forms
for b at (u,g) and (a,v). Here a and c do not depend on z. -/
theorem HankelBound.shift {b : H2} (hb : HankelBound b) (d : Bool) :
    HankelBound (axis d b) := by
  obtain ⟨C,h⟩ := hb
  have HC (f : H2) (hf : f ∈ finitePoly) (g v : H2)
      (hv : ∀ᵐ t, onT v t = onT f t * onT g t) :
      ‖⟪b,v⟫_ℂ‖ ≤ |C| * ‖f‖ * ‖g‖ := by
    rw [← form_eq b f g v hv]
    exact (h f hf g).trans (by gcongr; exact le_abs_self _)
  refine ⟨2 * |C|,?_⟩
  intro f hf g
  let P (y : H2) := ‖∫ t, onT f t * onT y t * conj (onT (axis d b) t)‖ ≤
      2 * |C| * ‖f‖ * ‖y‖
  have cl : IsClosed {y | P y} := by
    change ∀ᶠ m : ℕ in atTop, ∃ c, f = polynomial m c at hf
    obtain ⟨m,c,rfl⟩ := hf.exists
    have hc : Continuous (times m c) := by unfold times; fun_prop
    have eq (y : H2) := form_eq (axis d b) _ _ _ (times_eq torus_reads m c y)
    simp_rw [P,eq]
    exact isClosed_le (continuous_const.inner hc).norm (continuous_const.mul continuous_norm)
  suffices H : (finitePoly : Set H2) ⊆ {y | P y} from closure_minimal H cl (finite_dense g)
  intro k hk
  change P k
  dsimp only [P]
  obtain ⟨a,ha,u,hu,rfl⟩ := split_edge d hf
  obtain ⟨c,hc,v,hv,rfl⟩ := split_edge d (show k ∈ finitePoly from hk)
  obtain ⟨x,hx,hx'⟩ := edge_mul ha hc
  obtain ⟨y,hy,_⟩ := product_lift u hu (c + axis d v)
  obtain ⟨z,hz,_⟩ := product_lift a (edge_finite d ha) v
  have he : ∀ᵐ t, onT (x + axis d (y+z)) t =
      onT (a + axis d u) t * onT (c + axis d v) t := by
    filter_upwards [hx',hy,hz,torus_reads.add x (axis d (y+z)),
      torus_reads.add y z,torus_reads.add a (axis d u),torus_reads.add c (axis d v),
      torus_reads.shift d (y+z),torus_reads.shift d u,torus_reads.shift d v]
      with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    rw [h₄,h₈,h₅,h₁,h₂,h₃,h₆,h₇,h₉,h₁₀]
    ring
  rw [form_eq _ _ _ _ he,inner_add_right,inner_eq_zero_symm.mp (edge_ortho b hx),
    zero_add,(axis d).inner_map_map,inner_add_right]
  have h₁ := split_norm ha u
  have h₂ := split_norm hc v
  calc
    _ ≤ ‖⟪b,y⟫_ℂ‖ + ‖⟪b,z⟫_ℂ‖ := norm_add_le _ _
    _ ≤ |C| * ‖u‖ * ‖c + axis d v‖ + |C| * ‖a‖ * ‖v‖ :=
      add_le_add (HC u hu _ y hy) (HC a (edge_finite d ha) v z hz)
    _ ≤ |C| * ‖a + axis d u‖ * ‖c + axis d v‖ +
        |C| * ‖a + axis d u‖ * ‖c + axis d v‖ := by
      gcongr
      · exact h₁.2
      · exact h₁.1
      · exact h₂.2
    _ = _ := by ring

end Bidisc.Merged
end

/-! ## Quadrant -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- A bounded representative on the torus. All such functions are in L². -/
def BoundedOnTorus (φ : Lsq) : Prop := ∃ M : ℝ, ∀ᵐ t, ‖φ t‖ ≤ M

/-- Agreement of Fourier coefficients is required only for m,n strictly positive. -/
def StrictSymbol (b : H2) : Prop :=
  ∃ φ : Lsq, BoundedOnTorus φ ∧ ∀ i j : ℕ,
    ⟪b,basis (i+1) (j+1)⟫_ℂ = ⟪φ,Analytic.mon (i+1) (j+1)⟫_ℂ

def NoAxes (b : H2) : Prop :=
  (∀ i, ⟪b,basis i 0⟫_ℂ = 0) ∧ (∀ j, ⟪b,basis 0 j⟫_ℂ = 0)

def shiftBoth (b : H2) := axis true (axis false b)

theorem shiftBoth_noAxes (b : H2) : NoAxes (shiftBoth b) := by
  have E : shiftBoth b = axis false (axis true b) :=
    congrArg (fun A : Iso H2 => A b) Bidisc.Analytic.commute
  constructor
  · intro i
    rw [E]
    exact inner_eq_zero_symm.mp (first_w _ _)
  · intro j
    exact inner_eq_zero_symm.mp (first_z _ _)

theorem StrictSymbol.unshift {b : H2} (h : StrictSymbol (shiftBoth b)) : Symbol b := by
  obtain ⟨φ,⟨M,hM⟩,hp⟩ := h
  let ψ := fun t => conj (rot true t * rot false t) * φ t
  have hm : AEStronglyMeasurable ψ volume :=
    (show Continuous (fun t => conj (rot true t * rot false t)) by exact Complex.continuous_conj.comp ((rot_cont true).mul (rot_cont false))).aestronglyMeasurable.mul
      (Lp.memLp φ).1
  have hb : ∀ᵐ t, ‖ψ t‖ ≤ M := by
    filter_upwards [hM] with t ht
    simpa [ψ,norm_mul,rot] using ht
  have hψ : MemLp ψ 2 := MemLp.of_bound hm M hb
  have eq (f : H2) : ⟪hψ.toLp ψ,f.val⟫_ℂ = ∫ t, onT f t * conj (ψ t) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with t ht
    rw [ht,RCLike.inner_apply]
    rfl
  have E (i j : ℕ) : ⟪b,basis i j⟫_ℂ = ⟪hψ.toLp ψ,(basis i j).val⟫_ℂ := by
    have H := hp i j
    rw [shiftBoth,← axis_z,← axis_w,(axis true).inner_map_map,(axis false).inner_map_map] at H
    rw [H,eq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [mon_ae (i+1) (j+1),torus_reads.mono i j] with t hm₁ hm₂
    rw [RCLike.inner_apply,hm₁,hm₂]
    simp only [ψ,rot,map_mul,starRingEnd_self_apply,pow_succ]
    ring
  refine ⟨ψ,M,hm,hb,?_⟩
  intro f hf
  rw [← eq]
  change ∀ᶠ m : ℕ in atTop, ∃ c, f = polynomial m c at hf
  obtain ⟨m,c,rfl⟩ := hf.exists
  simp only [polynomial_eq,Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right,E]

theorem strict_obstruction {b : H2} (hb : HankelBound b) (hs : ¬ Symbol b) :
    HankelBound (shiftBoth b) ∧ NoAxes (shiftBoth b) ∧ ¬ StrictSymbol (shiftBoth b) :=
  ⟨(hb.shift false).shift true,shiftBoth_noAxes b,fun h => hs h.unshift⟩

end Bidisc.Merged
end

/-! ## Decomposition -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem BoundedOnTorus.add {a b : Lsq} (ha : BoundedOnTorus a) (hb : BoundedOnTorus b) :
    BoundedOnTorus (a+b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB,Lp.coeFn_add a b] with t ht hu hv
  rw [hv,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add ht hu)

theorem BoundedOnTorus.scale (z : ℂ) {a : Lsq} (ha : BoundedOnTorus a) :
    BoundedOnTorus (z • a) := by
  obtain ⟨A,hA⟩ := ha
  refine ⟨‖z‖ * A,?_⟩
  filter_upwards [hA,Lp.coeFn_smul z a] with t ht hu
  rw [hu,Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

def torusCoeff (f : Lsq) (i j : ℤ) := ⟪mFourierLp 2 (fun d : Bool => if d then i else j),f⟫_ℂ

def hilbertMultiplier (i : ℤ) : ℂ :=
  if 0 < i then -Complex.I else if i < 0 then Complex.I else 0

/-- Decomposition as a + H₁ c + H₂ d + H₁H₂ e, modulo arbitrary single-variable
terms. No condition is imposed at frequencies on either axis. -/
def ProductDecomposition (b : H2) : Prop :=
  ∃ a c d e : Lsq, BoundedOnTorus a ∧ BoundedOnTorus c ∧ BoundedOnTorus d ∧
    BoundedOnTorus e ∧ ∀ i j : ℤ, i ≠ 0 → j ≠ 0 →
      torusCoeff b.val i j = torusCoeff a i j +
        hilbertMultiplier i * torusCoeff c i j + hilbertMultiplier j * torusCoeff d i j +
        (hilbertMultiplier i * hilbertMultiplier j) * torusCoeff e i j

theorem ProductDecomposition.strict {b : H2} (h : ProductDecomposition b) : StrictSymbol b := by
  obtain ⟨a,c,d,e,ha,hc,hd,he,h⟩ := h
  let z := -Complex.I
  refine ⟨_,((ha.add (hc.scale z)).add (hd.scale z)).add (he.scale (z*z)),?_⟩
  intro i j
  have hi : (0 : ℤ) < ↑(i+1 : ℕ) := by omega
  have hj : (0 : ℤ) < ↑(j+1 : ℕ) := by omega
  have H := h _ _ hi.ne' hj.ne'
  simp only [hilbertMultiplier,if_pos hi,if_pos hj] at H
  conv_lhs => rw [← inner_conj_symm]
  conv_rhs => rw [← inner_conj_symm]
  simp only [inner_add_right,inner_smul_right]
  exact congrArg (starRingEnd ℂ) H

end Bidisc.Merged
end

/-! ## Pairing -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {ν : Measure Bidisk} [IsProbabilityMeasure ν] (h : SquareBound ν)

include h in
theorem restr_mem (f : H2) : MemLp (evalTwo f) 1 ν :=
  ⟨(continuous_two f).aestronglyMeasurable,lt_of_le_of_lt
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (continuous_two f).aestronglyMeasurable) ((h f).trans_lt ENNReal.ofReal_lt_top)⟩

def restrL : H2 →ₗ[ℂ] Lp ℂ 1 ν where
  toFun f := (restr_mem h f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(restr_mem h (f+g)).coeFn_toLp,(restr_mem h f).coeFn_toLp,
      (restr_mem h g).coeFn_toLp,Lp.coeFn_add ((restr_mem h f).toLp _) ((restr_mem h g).toLp _)]
      with z a b c e
    rw [a,e,Pi.add_apply,b,c]
    exact map_add (functional z) f g
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(restr_mem h (c • f)).coeFn_toLp,(restr_mem h f).coeFn_toLp,
      Lp.coeFn_smul c ((restr_mem h f).toLp _)] with z a b e
    simp only [RingHom.id_apply,a,e,Pi.smul_apply,b]
    exact map_smul (functional z) c f

theorem restr_norm (f : H2) : ENNReal.ofReal ‖restrL h f‖ = eLpNorm (evalTwo f) 1 ν := by
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae (restr_mem h f).coeFn_toLp

def restr : H2 →L[ℂ] Lp ℂ 1 ν :=
  (restrL h).mkContinuous (Real.sqrt 5532) (by
    intro f
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [restr_norm]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (continuous_two f).aestronglyMeasurable).trans (h f))

open NormedSpace
theorem ub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : ℕ → E)
    (h : ∀ L : E →L[ℂ] ℂ, ∃ B, ∀ n : ℕ, ‖L (x n)‖ ≤ B) :
    ∃ B, ∀ n, ‖x n‖ ≤ B := by
  let T : ℕ → Dual ℂ (Dual ℂ E) := fun n => inclusionInDoubleDual ℂ E (x n)
  have he (n : ℕ) : ‖T n‖ = ‖x n‖ := (inclusionInDoubleDualLi ℂ (E := E)).norm_map (x n)
  obtain ⟨B,hB⟩ := banach_steinhaus (g := T) (fun f => h f)
  exact ⟨B,fun n => (he n).symm.le.trans (hB n)⟩
theorem fatou {F : H1} {v : ℕ → H2}
    (lim : Tendsto (fun n => inject (v n)) atTop (𝓝 F)) {B : ℝ}
    (hB : ∀ n, ‖restr h (v n)‖ ≤ B) :
    Integrable (fun z => evalOne z F) ν := by
  rw [← memLp_one_iff_integrable]
  refine ⟨(continuous_one F).aestronglyMeasurable,?_⟩
  have e (z : Bidisk) : Tendsto (fun n => evalTwo (v n) z) atTop (𝓝 (evalOne z F)) :=
    (((evalOne z).continuous.tendsto F).comp lim).congr' (Eventually.of_forall (fun n => rfl))
  have H := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1) (μ := ν)
    (fun n => (continuous_two (v n)).aestronglyMeasurable) (fun z => evalOne z F) (ae_of_all ν e)
  refine lt_of_le_of_lt (H.trans (liminf_le_of_le (h := ?_))) (ENNReal.ofReal_lt_top (r := B))
  intro a ha
  obtain ⟨n,hn⟩ := ha.exists
  exact hn.trans ((restr_norm h (v n)).symm.le.trans (ENNReal.ofReal_le_ofReal (hB n)))

theorem unbounded_pairing {F : H1} (bad : ¬ Integrable (fun z => evalOne z F) ν)
    (h : SquareBound ν) :
    ∃ L : Lp ℂ 1 ν →L[ℂ] ℂ, ¬ ∃ C : ℝ, ∀ f : H2, f ∈ finitePoly → ‖L (restr h f)‖ ≤ C * ‖inject f‖ := by
  obtain ⟨v,hv,lim⟩ := Radial.approx F
  by_contra hn
  have E : ∀ L : Lp ℂ 1 ν →L[ℂ] ℂ, ∃ B, ∀ n, ‖L (restr h (v n))‖ ≤ B := by
    intro L
    obtain ⟨C,hC⟩ := not_not.mp (fun h => hn ⟨L,h⟩)
    obtain ⟨B,hB⟩ := (lim.norm.const_mul C).bddAbove_range
    exact ⟨B,fun n => (hC _ (hv n)).trans (hB (Set.mem_range_self n))⟩
  obtain ⟨B,hB⟩ := ub (fun n => restr h (v n)) E
  exact bad (fatou h lim hB)

end Bidisc.Merged
end

/-! ## Nehari -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {ν : Measure Bidisk} [IsProbabilityMeasure ν]

theorem product_bound {f g v : H2} (he : ∀ z, evalTwo v z=evalTwo f z * evalTwo g z)
    (h : SquareBound ν) :
    ‖restr h v‖ ≤ (Real.sqrt 5532)^2 * ‖f‖ * ‖g‖ := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  change ENNReal.ofReal ‖restrL h v‖ ≤ _
  rw [restr_norm, show evalTwo v = evalTwo f • evalTwo g from funext he]
  apply (eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=2) (continuous_two g).aestronglyMeasurable
    (continuous_two f).aestronglyMeasurable).trans
  apply (mul_le_mul' (h f) (h g)).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by congr 1;ring)

theorem symbol_bound {b : H2} (h : Symbol b) :
    ∃ C : ℝ, ∀ f ∈ finitePoly, ‖⟪b,f⟫_ℂ‖ ≤ C * ‖inject f‖ := by
  obtain ⟨φ,M,_,hφ,eq⟩ := h
  refine ⟨M,?_⟩
  intro f hf
  rw [eq f hf]
  change _ ≤ M * ‖forget f‖
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ (fun t => norm_nonneg _)) ((L1.integrable_coeFn (forget f)).norm.const_mul M) ?_)
  filter_upwards [forget_ae f,hφ] with t ht hu
  simp only [norm_mul, RCLike.norm_conj, ht, starRingEnd_apply, norm_star]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

theorem nehari_strong :
    ∃ b : H2, HankelBound b ∧ ¬ ∃ C : ℝ, ∀ f ∈ finitePoly, ‖⟪b,f⟫_ℂ‖ ≤ C * ‖inject f‖ := by
  obtain ⟨ν,F,hν,h,hbad,_⟩ := Analytic.counterexample
  letI : IsProbabilityMeasure ν := hν
  obtain ⟨L,hL⟩ := unbounded_pairing hbad h
  let b := (InnerProductSpace.toDual ℂ H2).symm (L.comp (restr h))
  have rep (v : H2) : ⟪b,v⟫_ℂ = L (restr h v) := InnerProductSpace.toDual_symm_apply
  refine ⟨b,⟨‖L‖ * (Real.sqrt 5532)^2,?_⟩,?_⟩
  · intro f hf g
    obtain ⟨v,hv,he⟩ := product_lift f hf g
    have e : (∫ t, onT f t * onT g t * conj (onT b t)) = L (restr h v) := by
      rw [←rep,inner_formula]
      apply integral_congr_ae
      filter_upwards [hv] with t ht
      rw [ht]
    rw [e]
    refine (L.le_opNorm _).trans ?_
    rw [mul_assoc ‖L‖,mul_assoc ‖L‖]
    exact mul_le_mul_of_nonneg_left (product_bound he h) (norm_nonneg _)
  · intro hφ
    obtain ⟨M,hM⟩ := hφ
    exact hL ⟨M,fun f hf => by rw [← rep]; exact hM f hf⟩

theorem nehari : ∃ b : H2, HankelBound b ∧ ¬ Symbol b := by
  obtain ⟨b,hb,h⟩ := nehari_strong
  exact ⟨b,hb,fun hφ => h (symbol_bound hφ)⟩
end Bidisc.Merged
end

/-! ## ProductBMO -/

/-!
The product BMO seminorm defined by the mixed gradient ignores the axes.
We therefore work with symbols having zero Fourier coefficients on both axes.

The theorem `product_bmo_obstruction` also gives a Fourier obstruction.
-/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem shiftBoth_finite {f : H2} (hf : f ∈ finitePoly) : shiftBoth f ∈ finitePoly := by
  change ∀ᶠ m : ℕ in atTop, ∃ c, f = polynomial m c at hf
  obtain ⟨m,c,rfl⟩ := hf.exists
  simp only [shiftBoth,polynomial_eq,map_sum,map_smul,axis_w,axis_z]
  exact finitePoly.sum_mem fun i _ => finitePoly.sum_mem fun j _ =>
    finitePoly.smul_mem _ (finite_basis _ _)

theorem shiftBoth_norm (f : H2) : ‖inject (shiftBoth f)‖ = ‖inject f‖ := by
  change ‖forget (shiftBoth f)‖ = ‖forget f‖
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [forget_ae (shiftBoth f),forget_ae f,
    torus_reads.shift true (axis false f),torus_reads.shift false f] with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,shiftBoth,h₃,h₄]
  simp [norm_mul,rot]

/-- On these test polynomials the two Hilbert transforms act by -i and the
double transform by -1, so the four L¹ norms agree. -/
def MixedAnalyticBound (b : H2) : Prop :=
  ∃ C : ℝ, ∀ f ∈ finitePoly, NoAxes f → ‖⟪b,f⟫_ℂ‖ ≤ C * ‖inject f‖

theorem product_bmo_obstruction :
    ∃ b : H2, HankelBound b ∧ NoAxes b ∧ ¬ StrictSymbol b ∧
      ¬ ProductDecomposition b ∧ ¬ MixedAnalyticBound b := by
  obtain ⟨b,hb,h⟩ := nehari_strong
  obtain ⟨h₁,h₂,h₃⟩ := strict_obstruction hb (fun hs => h (symbol_bound hs))
  refine ⟨shiftBoth b,h₁,h₂,h₃,fun hd => h₃ hd.strict,?_⟩
  rintro ⟨C,hC⟩
  apply h
  refine ⟨C,?_⟩
  intro f hf
  have H := hC _ (shiftBoth_finite hf) (shiftBoth_noAxes f)
  rw [shiftBoth_norm,shiftBoth,shiftBoth,(axis true).inner_map_map,
    (axis false).inner_map_map] at H
  exact H

/-- Arcs of normalized length l in turns, including the endpoints. -/
def inArc (x : UnitAddCircle) (l : ℝ) (t : UnitAddCircle) : Prop :=
  ∃ a : ℝ, |a| ≤ l/2 ∧ t = x + (a : UnitAddCircle)

def inSquare (x : UnitAddCircle) (l : ℝ) (z : ℂ) : Prop :=
  ∃ t : UnitAddCircle, inArc x l t ∧ ∃ r ∈ Set.Ico (1-l) 1, z = (r : ℂ) * phase t

/-- Union of product Carleson squares over all arc rectangles in U. -/
def carlesonTent (U : Set Pair) : Set (ℂ × ℂ) :=
  {p | ∃ (x y : UnitAddCircle) (l m : ℝ), l ∈ Set.Ioc (0:ℝ) 1 ∧ m ∈ Set.Ioc (0:ℝ) 1 ∧
    (∀ s t, inArc x l s → inArc y m t → axes s t ∈ U) ∧
    inSquare x l p.1 ∧ inSquare y m p.2}

/-- For analytic b the mixed real gradient squared is four times the square
of the modulus of this derivative. The constant is absorbed in the bound. -/
def mixedDerivative (b : H2) (p : ℂ × ℂ) : ℂ :=
  deriv (fun z : ℂ => deriv (fun w : ℂ => extension (inject b) (z,w)) p.2) p.1

def productEnergy (b : H2) (U : Set Pair) : ℝ≥0∞ :=
  ∫⁻ p in carlesonTent U, ENNReal.ofReal
    (‖mixedDerivative b p‖^2 * (1 - ‖p.1‖^2) * (1 - ‖p.2‖^2))

def ProductBMO (b : H2) : Prop :=
  ∃ C : ℝ, ∀ U : Set Pair, IsOpen U → productEnergy b U ≤ ENNReal.ofReal C * volume U

end Bidisc.Merged
end

/-! ## Preorder -/

/-! The two preorder traversals in Section 4.1.
A vertex is its path from the root, with false denoting a left turn.
The height parameter counts all edges to a leaf. -/
namespace Quilt

def size : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + size n + size n

theorem size_pos (n : ℕ) : 0 < size n := by cases n <;> simp [size]

theorem size_eq (n : ℕ) : size n + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [size, pow_succ, ← ih]; omega

/-- Preorder that visits the child `first` first. -/
def rank (first : Bool) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | n+1, d :: p => 1 + (if d = first then 0 else size n) + rank first n p

abbrev x := rank false
abbrev y := rank true

variable {n : ℕ} {a b c : List Bool}

theorem subtree_end (d : Bool) (ha : a.length ≤ n) :
    rank d n a + size (n-a.length) ≤ size n := by
  induction n generalizing a with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ha), rank]
  | succ n ih =>
    cases a with
    | nil => simp [rank]
    | cons e a =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at ha
      specialize ih ha
      simp only [rank, List.length_cons, Nat.succ_sub_succ_eq_sub, size]
      split <;> omega

theorem rank_lt (d : Bool) (ha : a.length ≤ n) : rank d n a < size n := by
  have := subtree_end d ha
  have := size_pos (n-a.length)
  omega

theorem rank_pos (d : Bool) (ha : a.length ≤ n) (h : a ≠ []) : 0 < rank d n a := by
  cases a <;> cases n <;> simp_all [rank]

theorem rank_nil (d : Bool) (n : ℕ) : rank d n [] = 0 := by cases n <;> rfl

theorem subtree (d : Bool) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    a <+: b ↔ rank d n a ≤ rank d n b ∧ rank d n b < rank d n a + size (n-a.length) := by
  induction n generalizing a b with
  | zero =>
    simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ha),
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hb), rank, size]
  | succ n ih =>
    cases a with
    | nil => simp [rank_nil, rank_lt d hb]
    | cons e a =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at ha
      cases b with
      | nil => simp [rank, List.prefix_nil]
      | cons f b =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hb
        have h := subtree_end d ha
        have k := rank_lt d hb
        simp only [List.cons_prefix_cons, rank, List.length_cons, Nat.succ_sub_succ_eq_sub,
          ih ha hb]
        cases d <;> cases e <;> cases f <;> simp <;> omega

theorem rank_inj (d : Bool) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    rank d n a = rank d n b ↔ a = b := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  have hab := (subtree d ha hb).mpr ⟨h.le, by rw [h]; exact Nat.lt_add_of_pos_right (size_pos _)⟩
  have hba := (subtree d hb ha).mpr ⟨h.ge, by rw [h]; exact Nat.lt_add_of_pos_right (size_pos _)⟩
  exact hab.eq_of_length (le_antisymm hab.length_le hba.length_le)

theorem rank_interval (d : Bool) (ha : a.length ≤ n) (hb : b.length ≤ n)
    (hc : c.length ≤ n) (hab : a <+: b) (hac : rank d n a ≤ rank d n c)
    (hcb : rank d n c ≤ rank d n b) : a <+: c :=
  (subtree d ha hc).mpr ⟨hac, hcb.trans_lt ((subtree d ha hb).mp hab).2⟩

theorem le_both (ha : a.length ≤ n) (hb : b.length ≤ n) :
    x n a ≤ x n b ∧ y n a ≤ y n b ↔ a <+: b := by
  induction n generalizing a b with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ha), x, y, rank]
  | succ n ih =>
    cases a with
    | nil => simp [x, y, rank_nil]
    | cons e a =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at ha
      cases b with
      | nil => simp [x, y, rank, List.prefix_nil]
      | cons f b =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hb
        have hx := rank_lt false hb
        have hy := rank_lt true hb
        simp only [List.cons_prefix_cons, ← ih ha hb, x, y, rank]
        cases e <;> cases f <;> simp <;> omega

theorem lt_both (ha : a.length ≤ n) (hb : b.length ≤ n) :
    x n a < x n b ∧ y n a < y n b ↔ a <+: b ∧ a ≠ b := by
  rw [← le_both ha hb, lt_iff_le_and_ne, lt_iff_le_and_ne,
    show x n a ≠ x n b ↔ a ≠ b from not_congr (rank_inj false ha hb),
    show y n a ≠ y n b ↔ a ≠ b from not_congr (rank_inj true ha hb)]
  tauto

theorem rank_sum (ha : a.length ≤ n) :
    x n a + y n a + size (n-a.length) = size n + a.length := by
  induction n generalizing a with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ha), x, y, rank]
  | succ n ih =>
    cases a with
    | nil => simp [x, y, rank]
    | cons d a =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at ha
      specialize ih ha
      cases d <;> simp [x,y,rank,size] at * <;> omega

theorem leaf_area (h : a.length = n+1) :
    x (n+1) a + y (n+1) a = size (n+1) + n := by
  have := rank_sum h.le
  rw [h, Nat.sub_self, show size 0 = 1 from rfl] at this
  omega

theorem x_lt (ha : a.length ≤ n) : x n a < size n := rank_lt false ha
theorem y_lt (ha : a.length ≤ n) : y n a < size n := rank_lt true ha
theorem x_pos (ha : a.length ≤ n) (h : a ≠ []) : 0 < x n a := rank_pos false ha h
theorem y_pos (ha : a.length ≤ n) (h : a ≠ []) : 0 < y n a := rank_pos true ha h
theorem x_inj (ha : a.length ≤ n) (hb : b.length ≤ n) : x n a = x n b ↔ a = b :=
  rank_inj false ha hb
theorem y_inj (ha : a.length ≤ n) (hb : b.length ≤ n) : y n a = y n b ↔ a = b :=
  rank_inj true ha hb
theorem x_interval (ha : a.length ≤ n) (hb : b.length ≤ n) (hc : c.length ≤ n)
    (hab : a <+: b) (hac : x n a ≤ x n c) (hcb : x n c ≤ x n b) : a <+: c :=
  rank_interval false ha hb hc hab hac hcb
theorem y_interval (ha : a.length ≤ n) (hb : b.length ≤ n) (hc : c.length ≤ n)
    (hab : a <+: b) (hac : y n a ≤ y n c) (hcb : y n c ≤ y n b) : a <+: c :=
  rank_interval true ha hb hc hab hac hcb

end Quilt

/-! ## Digits -/

/-! Product laws on finite digit strings. -/
namespace Quilt
open Finset
noncomputable section

structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]

def uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  p _ := (Fintype.card A : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

def Law.mean (P : Law A) (f : A → ℝ) := ∑ a, P.p a * f a

namespace Law
variable (P : Law A)
@[simp] theorem const (c : ℝ) : P.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, P.total, one_mul]

theorem mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : P.mean f ≤ P.mean g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonneg a)

theorem add (f g : A → ℝ) :
    P.mean (fun a => f a + g a) = P.mean f + P.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem sub (f g : A → ℝ) :
    P.mean (fun a => f a - g a) = P.mean f - P.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem swap (Q : Law B) (f : A → B → ℝ) :
    P.mean (fun a => Q.mean (f a)) = Q.mean (fun b => P.mean (fun a => f a b)) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

end Law

def independent (P : I → Law A) : Law (I → A) where
  p w := ∏ i, (P i).p (w i)
  nonneg _ := prod_nonneg fun i _ => (P i).nonneg _
  total := by rw [← Fintype.prod_sum (fun i a => (P i).p a)]; simp [Law.total]

def Reads (s : I → Prop) (f : (I → A) → ℝ) :=
  ∀ u v : I → A, (∀ i, s i → u i = v i) → f u = f v

/-- Swap the coordinates read by f between two copies of the sample. -/
theorem disjoint_mean (P : I → Law A) {s t : I → Prop} {f g : (I → A) → ℝ}
    (hf : Reads s f) (hg : Reads t g) (h : ∀ i, s i → ¬t i) :
    (independent P).mean (fun w => f w * g w) =
    (independent P).mean f * (independent P).mean g := by
  classical
  let W := (I → A) × (I → A)
  let swap : W → W := fun w =>
    (fun i => if s i then w.2 i else w.1 i, fun i => if s i then w.1 i else w.2 i)
  have sw : Function.Involutive swap := by
    intro w
    apply Prod.ext <;> funext i <;> by_cases hi : s i <;> simp [swap, hi]
  let L := independent P
  let H : W → ℝ := fun w => L.p w.1 * (f w.1 * g w.1) * L.p w.2
  have eq (w : W) : H (swap w) = L.p w.1 * g w.1 * (L.p w.2 * f w.2) := by
    have e : L.p (swap w).1 * L.p (swap w).2 = L.p w.1 * L.p w.2 := by
      simp only [L, independent, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases hi : s i <;> simp [swap, hi, mul_comm]
    have ef : f (swap w).1 = f w.2 := hf _ _ fun i hi => by simp [swap, hi]
    have eg : g (swap w).1 = g w.1 := hg _ _ fun i hi => by
      have ns : ¬s i := fun hs => h i hs hi
      simp [swap, ns]
    unfold H
    rw [ef, eg]
    linear_combination f w.2 * g w.1 * e
  have aux := Equiv.sum_comp (sw.toPerm swap) H
  change (∑ w, H (swap w)) = ∑ w, H w at aux
  simp only [W, eq, Fintype.sum_prod_type, H, ← mul_sum, L.total, mul_one, ← sum_mul] at aux
  rw [mul_comm]
  exact aux.symm

/-- Refresh one coordinate with an independent sample. -/
theorem refresh (P : I → Law A) (i : I) (f : (I → A) → ℝ) :
    (independent P).mean (fun w => (P i).mean (fun a => f (Function.update w i a))) =
    (independent P).mean f := by
  let W := (I → A) × A
  let swap : W → W := fun w => (Function.update w.1 i w.2, w.1 i)
  have sw : Function.Involutive swap := by
    intro w
    simp [swap]
  let L := independent P
  let H : W → ℝ := fun w => L.p w.1 * f w.1 * (P i).p w.2
  have eq (w : W) : H (swap w) =
      L.p w.1 * ((P i).p w.2 * f (Function.update w.1 i w.2)) := by
    have e : L.p (swap w).1 * (P i).p (swap w).2 = L.p w.1 * (P i).p w.2 := by
      simp only [L, independent, swap]
      rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
        (fun j => (P j).p (w.1 j)) (mem_univ i), Function.update_self]
      have ep : (∏ j ∈ univ.erase i, (P j).p (Function.update w.1 i w.2 j)) =
          ∏ j ∈ univ.erase i, (P j).p (w.1 j) := by
        exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [ep]
      ring
    unfold H
    rw [mul_right_comm, e, mul_assoc]
  have aux := Equiv.sum_comp (sw.toPerm swap) H
  change (∑ w, H (swap w)) = ∑ w, H w at aux
  simp only [W, eq, Fintype.sum_prod_type, H, ← mul_sum, (P i).total, mul_one] at aux
  exact aux

end
end Quilt

namespace Quilt
open Finset
noncomputable section
/-- Each row and column of the relation occupies half the alphabet. -/
structure Gate (A : Type) [Fintype A] [Nonempty A] where
  hit : A → A → ℝ
  indicator : ∀ a b, hit a b = 0 ∨ hit a b = 1
  col : ∀ b, (uniform A).mean (fun a => hit a b) = 1/2
  row : ∀ a, (uniform A).mean (hit a) = 1/2

variable {A B I : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  [Fintype I] [DecidableEq I]

theorem Gate.half (G : Gate A) {P : I → Law A} {i j : I} (h : i ≠ j)
    (hu : P i = uniform A ∨ P j = uniform A) :
    (independent P).mean (fun w => G.hit (w i) (w j)) = 1/2 := by
  rcases hu with hi | hj
  · rw [← refresh P i]
    simp only [hi, Function.update_self, Function.update_of_ne h.symm, G.col, Law.const]
  · rw [← refresh P j]
    simp only [hj, Function.update_self, Function.update_of_ne h, G.row, Law.const]

omit [Nonempty B] in
theorem uniform_formula (f : A → ℝ) :
    (uniform A).mean f = (Fintype.card A : ℝ)⁻¹ * ∑ a, f a := by
  simp [Law.mean, uniform, mul_sum]

theorem uniform_first (f : A → ℝ) :
    (uniform (A × B)).mean (fun w => f w.1) = (uniform A).mean f := by
  simp only [uniform_formula, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  field_simp [Fintype.card_ne_zero]
  ring

/-- Passing to longer blocks by ignoring trailing digits. -/
def Gate.extend (G : Gate A) (B : Type) [Fintype B] [Nonempty B] : Gate (A × B) where
  hit a b := G.hit a.1 b.1
  indicator _ _ := G.indicator _ _
  col b := (uniform_first (B := B) (fun a => G.hit a b.1)).trans (G.col _)
  row a := (uniform_first (B := B) (G.hit a.1)).trans (G.row _)

variable {q : ℕ} [NeZero q]

theorem cyclic_half (hq : q/2*2 = q) (e : Equiv.Perm (ZMod q)) :
    (uniform (ZMod q)).mean (fun z => if (e z).val < q/2 then 1 else 0) = 1/2 := by
  have hc : (univ.filter fun z : ZMod q => z.val < q/2).card = q/2 := by
    have hu : (univ.filter fun z : ZMod q => z.val < q/2).image ZMod.val = range (q/2) := by
      ext k
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hk
        have h : (k : ZMod q).val = k := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact ⟨k, h.symm ▸ hk, h⟩
    rw [← card_image_of_injective _ (ZMod.val_injective q), hu, card_range]
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hq' : ((q/2 : ℕ) : ℝ)*2 = q := by exact_mod_cast hq
  rw [uniform_formula, Equiv.sum_comp e (fun z => if z.val < q/2 then (1:ℝ) else 0),
    sum_boole, hc, ZMod.card]
  field_simp
  linarith

/-- The gate in Section 4.1 on the leading q-ary digit. -/
def cyclic (hq : q/2*2 = q) : Gate (ZMod q) where
  hit a b := if (a - b + (↑(q/4) : ZMod q)).val < q/2 then 1 else 0
  indicator _ _ := by split <;> simp
  col b := cyclic_half hq ((Equiv.subRight b).trans (Equiv.addRight (↑(q/4))))
  row a := cyclic_half hq ((Equiv.subLeft a).trans (Equiv.addRight (↑(q/4))))

end
end Quilt

/-! ## Grid -/

noncomputable section
namespace Quilt
open Finset
variable {A : Type} {N : ℕ}

def code (d : A ≃ Fin N) (w : ℕ → A) : ℕ → ℕ
  | 0 => 0
  | i+1 => N * code d w i + (d (w i)).val

variable (d : A ≃ Fin N) (w : ℕ → A)
theorem code_lt (i : ℕ) : code d w i < N^i := by
  induction i with
  | zero => simp [code]
  | succ i ih =>
    rw [code,pow_succ'] 
    have H := Nat.mul_le_mul_left N ih
    rw [Nat.mul_succ] at H
    exact (Nat.add_lt_add_left (d (w i)).isLt _).trans_le H

theorem code_interval {i j : ℕ} (h : i ≤ j) :
    code d w i * N^(j-i) ≤ code d w j ∧ code d w j < (code d w i + 1) * N^(j-i) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [Nat.succ_sub hij, pow_succ,← mul_assoc,← mul_assoc, code, mul_comm N]
    constructor
    · exact (Nat.mul_le_mul_right N ih.1).trans (Nat.le_add_right _ _)
    · have h' := Nat.mul_le_mul_right N ih.2
      rw [Nat.succ_mul] at h'
      exact (Nat.add_lt_add_left (d (w j)).isLt _).trans_le h'

theorem code_div {i j : ℕ} (h : i ≤ j) :
    code d w j / N^(j-i) = code d w i := by
  have H := code_interval d w h
  have hp := pow_pos (show 0 < N from Nat.zero_lt_of_lt (d (w 0)).isLt) (j-i)
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr H.2))
    ((Nat.le_div_iff_mul_le hp).mpr H.1)

theorem code_eq_iff (v : ℕ → A) (j : ℕ) :
    code d w j = code d v j ↔ ∀ i < j, w i = v i := by
  constructor
  · intro e i hi
    have H : code d w (i+1) = code d v (i+1) := by
      rw [←code_div d w hi, ←code_div d v hi,e]
    have J : code d w i = code d v i := by
      rw [←code_div d w hi.le,←code_div d v hi.le,e]
    rw [code,code,J] at H
    exact d.injective (Fin.ext (Nat.add_left_cancel H))
  · induction j with
    | zero => simp [code]
    | succ j ih =>
      intro e
      rw [code,code,ih (fun i hi => e i (by omega)),e j (by omega)]

end Quilt
end

/-! ## Quilt -/

/-! Digit model of the dyadic rectangles of Sections 4.1 and 4.2.
Each side of the square has L+1 digit blocks. Positions are numbered from zero.
For an alphabet of cardinality N, fixing the first i blocks gives an N-adic
interval of length 1/N^i. The two coordinates have opposite preorder rankings. -/
namespace Quilt
noncomputable section

abbrev Slot (L : ℕ) := Bool × Fin (L+1)
abbrev Point (A : Type) (L : ℕ) := Slot L → A
abbrev Pair := Bool → ℕ
variable {A : Type} [Fintype A] [Nonempty A] {L : ℕ}

def slot (L : ℕ) (u : Pair) (d : Bool) : Slot L :=
  (d, ⟨u d % (L+1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

def event (G : Gate A) (u : Pair) (w : Point A L) :=
  G.hit (w (slot L u false)) (w (slot L u true))

/-- L is an upper bound on the indices in the subtree with n more
tested levels and one final untested level. -/
def Inside (L n : ℕ) (u : Pair) := ∀ d, u d + size (n+1) ≤ L+1

def child (n : ℕ) (u : Pair) (b : Bool) : Pair :=
  fun d => u d + 1 + if b = d then 0 else size (n+1)

def Fits (k : Pair) (u : Pair) : Prop := ∀ d, k d ≤ u d

instance (k u : Pair) : Decidable (Fits k u) := by unfold Fits; infer_instance

/-- Count accepted paths whose associated left child specifies at least k
blocks in each coordinate. The ambient root has no digit test. -/
def count (G : Gate A) (k : Pair) : ℕ → Pair → Point A L → ℝ
  | 0, u, _ => if Fits k (fun d => u d + if d then 2 else 1) then 1 else 0
  | n+1, u, w =>
    event G (child n u false) w * count G k n (child n u false) w +
    event G (child n u true) w * count G k n (child n u true) w

def covered (G : Gate A) (n : ℕ) (u : Pair) (w : Point A L) :=
  if 0 < count G 0 n u w then (1:ℝ) else 0

def Free (P : Slot L → Law A) (k : Pair) :=
  ∀ i : Slot L, k i.1 ≤ i.2.val → P i = uniform A

variable {n : ℕ} {u k : Pair} {P : Slot L → Law A} (G : Gate A)

theorem Inside.child_inside (h : Inside L (n+1) u) (b : Bool) : Inside L n (child n u b) := by
  intro d
  specialize h d
  rw [size] at h
  unfold child
  split <;> omega

theorem Inside.value (h : Inside L n u) (d : Bool) : (slot L u d).2.val = u d := by
  specialize h d
  have := size_pos (n+1)
  exact Nat.mod_eq_of_lt (by omega)

theorem event_half (h : Inside L n u) (hp : Free P k) (ha : ∃ d, k d ≤ u d) :
    (independent P).mean (event G u) = 1/2 := by
  apply G.half (i := slot L u false) (j := slot L u true) (by simp [slot])
  rcases ha with ⟨d,hd⟩
  have hp' := hp (slot L u d) (by rw [h.value]; exact hd)
  cases d
  · exact .inl hp'
  · exact .inr hp'

theorem event_range (P : Slot L → Law A) (u : Pair) :
    0 ≤ (independent P).mean (event G u) ∧ (independent P).mean (event G u) ≤ 1 := by
  have h (w : Point A L) : event G u w = 0 ∨ event G u w = 1 := G.indicator _ _
  constructor
  · rw [← (independent P).const 0]
    exact (independent P).mono fun w => by rcases h w with e|e <;> simp [e]
  · rw [← (independent P).const 1]
    exact (independent P).mono fun w => by rcases h w with e|e <;> simp [e]

def below (n : ℕ) (u : Pair) (i : Slot L) :=
  u i.1 < i.2.val ∧ i.2.val < u i.1 + size (n+1)

def within (n : ℕ) (u : Pair) (i : Slot L) :=
  u i.1 ≤ i.2.val ∧ i.2.val < u i.1 + size (n+1)

theorem below_child (b : Bool) {i : Slot L} (hi : within n (child n u b) i) :
    below (n+1) u i := by
  unfold within child at hi
  unfold below
  rw [size]
  split at hi <;> omega

theorem count_reads (k : Pair) (h : Inside L n u) :
    Reads (below n u) (count G k n u : Point A L → ℝ) := by
  induction n generalizing u with
  | zero => intro w v eq; rfl
  | succ n ih =>
    intro w v eq
    have e (b : Bool) : event G (child n u b) w = event G (child n u b) v := by
      have hh := h.child_inside b
      have e' (d : Bool) : w (slot L (child n u b) d) = v (slot L (child n u b) d) := by
        apply eq
        apply below_child
        unfold within
        rw [hh.value]
        exact ⟨le_rfl, Nat.lt_add_of_pos_right (size_pos _)⟩
      unfold event
      rw [e', e']
    have c (b : Bool) : count G k n (child n u b) w = count G k n (child n u b) v :=
      ih (h.child_inside b) w v fun i hi => eq i (below_child b ⟨hi.1.le,hi.2⟩)
    rw [count, count, e, e, c, c]

theorem covered_reads (h : Inside L n u) :
    Reads (below n u) (covered G n u : Point A L → ℝ) := by
  intro w v eq
  unfold covered
  rw [count_reads G 0 h w v eq]

theorem parent_mean {f : Point A L → ℝ} (P : Slot L → Law A)
    (h : Inside L n u) (hf : Reads (below n u) f) :
    (independent P).mean (fun w => event G u w * f w) =
    (independent P).mean (event G u) * (independent P).mean f := by
  apply disjoint_mean P (s := fun i => u i.1 = i.2.val) _ hf
  · intro i he hi
    exact (ne_of_lt hi.1) he
  · intro w v eq
    unfold event
    rw [eq _ (h.value false).symm, eq _ (h.value true).symm]

theorem count_mean (P : Slot L → Law A) (k : Pair) (h : Inside L (n+1) u) :
    (independent P).mean (count G k (n+1) u) =
      (independent P).mean (event G (child n u false)) *
        (independent P).mean (count G k n (child n u false)) +
      (independent P).mean (event G (child n u true)) *
        (independent P).mean (count G k n (child n u true)) := by
  simp only [show count G k (n+1) u (L := L) = fun w =>
    event G (child n u false) w * count G k n (child n u false) w +
    event G (child n u true) w * count G k n (child n u true) w from funext (fun w => count.eq_2 _ _ _ w _),
    Law.add]
  rw [parent_mean G P (h.child_inside false) (count_reads G k (h.child_inside false)),
    parent_mean G P (h.child_inside true) (count_reads G k (h.child_inside true))]

theorem count_zero (hk : ∃ d, u d + size (n+1) ≤ k d) (w : Point A L) :
    count G k n u w = 0 := by
  induction n generalizing u with
  | zero =>
    rw [count, if_neg]
    rintro hf
    obtain ⟨d,hd⟩ := hk
    specialize hf d
    cases d <;> simp [size] at hf hd <;> omega
  | succ n ih =>
    have hh (b : Bool) : count G k n (child n u b) w = 0 := by
      apply ih
      obtain ⟨d,hd⟩ := hk
      rw [size] at hd
      refine ⟨d, ?_⟩
      unfold child
      split <;> omega
    rw [count, hh, hh, mul_zero, mul_zero, zero_add]

theorem normalization (h : Inside L n u) :
    (independent (fun _ : Slot L => uniform A)).mean (count G 0 n u) = 1 := by
  induction n generalizing u with
  | zero =>
    have hh : Fits 0 (fun d => u d + if d then 2 else 1) := fun _ => Nat.zero_le _
    have eq (w : Point A L) : count G 0 0 u w = 1 := by rw [count, if_pos hh]
    exact (congrArg _ (funext eq)).trans (Law.const _ _)
  | succ n ih =>
    have hp : Free (fun _ : Slot L => uniform A) 0 := fun _ _ => rfl
    have he (b : Bool) := event_half G (h.child_inside b) hp ⟨false, Nat.zero_le _⟩
    rw [count_mean G _ _ h, he, he, ih (h.child_inside false), ih (h.child_inside true)]
    norm_num

/-- If both subtrees fit, each has at least one free digit at its root.
If one subtree is too small in either direction, it contributes zero. -/
theorem packing (h : Inside L n u) (hp : Free P k) :
    (independent P).mean (count G k n u) ≤ 1 := by
  induction n generalizing u with
  | zero =>
    rw [← (independent P).const 1]
    apply Law.mono
    intro w
    rw [count]
    split <;> norm_num
  | succ n ih =>
    let Lw := independent P
    let m (b : Bool) := Lw.mean (event G (child n u b))
    let c (b : Bool) := Lw.mean (count G k n (child n u b))
    have hc (b : Bool) : c b ≤ 1 := ih (h.child_inside b)
    have hm (b : Bool) : 0 ≤ m b ∧ m b ≤ 1 := event_range G P _
    have ht (b : Bool) : m b * c b ≤ 1 :=
      (mul_le_of_le_one_right (hm b).1 (hc b)).trans (hm b).2
    have he (b : Bool) (hb : u b + 1 + size (n+1) ≤ k b) : c b = 0 := by
      have hh : ∃ d, child n u b d + size (n+1) ≤ k d := ⟨b, by simpa [child] using hb⟩
      exact (congrArg Lw.mean (funext (count_zero G hh))).trans (Law.const _ _)
    rw [count_mean G _ _ h]
    change m false * c false + m true * c true ≤ 1
    by_cases h₁ : u false + 1 + size (n+1) ≤ k false
    · rw [he false h₁, mul_zero, zero_add]
      exact ht true
    by_cases h₂ : u true + 1 + size (n+1) ≤ k true
    · rw [he true h₂, mul_zero, add_zero]
      exact ht false
    have e₁ : m false = 1/2 :=
      event_half G (h.child_inside false) hp ⟨true, by simp [child]; omega⟩
    have e₂ : m true = 1/2 :=
      event_half G (h.child_inside true) hp ⟨false, by simp [child]; omega⟩
    rw [e₁,e₂]
    linarith [hc false,hc true]

theorem count_nonneg (k : Pair) (n : ℕ) (u : Pair) (w : Point A L) :
    0 ≤ count G k n u w := by
  induction n generalizing u with
  | zero => rw [count]; split <;> simp
  | succ n ih =>
    have hh (v : Pair) : 0 ≤ event G v w := by
      unfold event
      rcases G.indicator (w (slot L v false)) (w (slot L v true)) with e|e <;> simp [e]
    rw [count]
    exact add_nonneg (mul_nonneg (hh _) (ih _)) (mul_nonneg (hh _) (ih _))

theorem covered_step (n : ℕ) (u : Pair) (w : Point A L) :
    let b := fun d => event G (child n u d) w * covered G n (child n u d) w
    covered G (n+1) u w = b false + b true - b false * b true := by
  dsimp only
  have hh (v : Pair) : event G v w = 0 ∨ event G v w = 1 := G.indicator _ _
  have aux (v : Pair) : count G 0 n v w = 0 ∨ 0 < count G 0 n v w :=
    (count_nonneg G 0 n v w).eq_or_lt.imp_left Eq.symm
  unfold covered
  rw [count]
  rcases hh (child n u false) with h₁|h₁ <;> rcases hh (child n u true) with h₂|h₂ <;>
    rcases aux (child n u false) with h₃|h₃ <;> rcases aux (child n u true) with h₄|h₄ <;>
    norm_num [h₁,h₂,h₃,h₄]
  exact add_pos h₃ h₄

theorem covered_root_reads (h : Inside L n u) :
    Reads (within n u) (fun w : Point A L => event G u w * covered G n u w) := by
  intro w v eq
  have he (d : Bool) : w (slot L u d) = v (slot L u d) := by
    apply eq
    unfold within
    rw [h.value]
    exact ⟨le_rfl, Nat.lt_add_of_pos_right (size_pos _)⟩
  have hc := covered_reads G h w v fun i hi => eq i ⟨hi.1.le,hi.2⟩
  unfold event
  dsimp only
  rw [hc,he,he]

def eta : ℕ → ℝ
  | 0 => 1
  | n+1 => eta n - (eta n)^2/4

theorem union_exact (h : Inside L n u) :
    (independent (fun _ : Slot L => uniform A)).mean (covered G n u) = eta n := by
  let P := fun _ : Slot L => uniform A
  induction n generalizing u with
  | zero =>
    have hh : Fits 0 (fun d => u d + if d then 2 else 1) := fun _ => Nat.zero_le _
    have eq (w : Point A L) : covered G 0 u w = 1 := by simp [covered,count,hh]
    rw [funext eq, Law.const, eta]
  | succ n ih =>
    let B (d : Bool) := fun w : Point A L =>
      event G (child n u d) w * covered G n (child n u d) w
    have hB (d : Bool) : (independent P).mean (B d) = eta n / 2 := by
      have hp : Free P 0 := fun _ _ => rfl
      have he := event_half G (h.child_inside d) hp ⟨false, Nat.zero_le _⟩
      have hh := h.child_inside d
      unfold B P at *
      rw [parent_mean G _ hh (covered_reads G hh), he, ih hh]
      ring
    have hd : (independent P).mean (fun w => B false w * B true w) =
        (independent P).mean (B false) * (independent P).mean (B true) := by
      apply disjoint_mean P (covered_root_reads G (h.child_inside false))
        (covered_root_reads G (h.child_inside true))
      intro i hf ht
      cases hi : i.1 <;> simp [within,child,hi] at hf ht <;> omega
    have e : (covered G (n+1) u : Point A L → ℝ) = fun w =>
      B false w + B true w - B false w * B true w := funext (covered_step G n u)
    change (independent P).mean _ = _
    rw [e,Law.sub,Law.add,hd,hB,hB,eta]
    ring

theorem eta_bound (n : ℕ) : 0 ≤ eta n ∧ eta n ≤ 4 / ((n:ℝ)+4) := by
  induction n with
  | zero => norm_num [eta]
  | succ n ih =>
    have h : 0 < (n:ℝ)+4 := by positivity
    have he : eta n ≤ 1 := ih.2.trans ((div_le_iff₀ h).mpr (by linarith))
    rw [eta, Nat.cast_succ]
    constructor
    · nlinarith [ih.1]
    · have h₁ := (le_div_iff₀ h).mp ih.2
      apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1+4)).mpr
      nlinarith only [sq_nonneg ((n+4:ℝ)*eta n - 4), h₁,
        mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr he),
        mul_nonneg (show (0:ℝ) ≤ n by positivity) (sq_nonneg (eta n))]

theorem union_bound (h : Inside L n u) :
    (independent (fun _ : Slot L => uniform A)).mean (covered G n u) ≤ 4 / ((n:ℝ)+4) :=
  (union_exact G h).le.trans (eta_bound n).2

end
end Quilt

/-! ## Cells -/

noncomputable section
namespace Quilt
open Finset
variable {N L : ℕ} [NeZero N]

abbrev Sample (N L : ℕ) := Point (Fin N) L

def digits (w : Sample N L) (b : Bool) (i : ℕ) := w (slot L (fun _ => i) b)

def index (k : Pair) (w : Sample N L) :=
  (code (Equiv.refl _) (digits w false) (k false),
   code (Equiv.refl _) (digits w true) (k true))

def cells (N : ℕ) (k : Pair) := range (N^(k false)) ×ˢ range (N^(k true))
def area (N : ℕ) (k : Pair) : ℝ := ((N:ℝ)^(k false) * N^(k true))⁻¹

omit [NeZero N] in
theorem index_mem (k : Pair) (w : Sample N L) : index k w ∈ cells N k :=
  mem_product.mpr ⟨mem_range.mpr (code_lt _ _ _),mem_range.mpr (code_lt _ _ _)⟩

def valid (L : ℕ) (k : Pair) := ∀ b, k b ≤ L+1

omit [NeZero N] in
theorem index_eq {k : Pair} (hk : valid L k) (v w : Sample N L) :
    index k v = index k w ↔ ∀ i : Slot L, i.2.val < k i.1 → v i = w i := by
  simp only [index, Prod.mk.injEq, code_eq_iff]
  constructor
  · intro h
    rintro ⟨b,i⟩ hi
    have e : digits v b i = digits w b i := by cases b; exact h.1 _ hi; exact h.2 _ hi
    simpa [digits,slot,Nat.mod_eq_of_lt i.isLt] using e
  · intro h
    have e (b : Bool) (i : ℕ) (hi : i < k b) : digits v b i = digits w b i := by
      apply h
      simpa [slot,Nat.mod_eq_of_lt (hi.trans_le (hk _))] using hi
    exact ⟨e false,e true⟩

def flat (N L : ℕ) [NeZero N] : Law (Sample N L) := independent (fun _ => uniform _)

def fix (k : Pair) (v : Sample N L) (i : Slot L) : Law (Fin N) :=
  if i.2.val < k i.1 then
    ⟨fun a => if v i = a then 1 else 0, fun a => by dsimp; split <;> simp,by simp⟩
  else uniform _

theorem fix_free (k : Pair) (v : Sample N L) : Free (fix k v) k :=
  fun _ hi => if_neg (not_lt.mpr hi)

theorem card_prefix {k : ℕ} (h : k ≤ L+1) :
    (univ.filter (fun i : Fin (L+1) => i.val < k)).card = k := by
  have E : (univ.filter (fun i : Fin (L+1) => i.val < k)).image Fin.val = range k := by
    ext x
    simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
    exact ⟨fun ⟨i,hi,e⟩ => e ▸ hi,fun hx => ⟨⟨x,hx.trans_le h⟩,hx,rfl⟩⟩
  rw [← card_image_of_injective _ Fin.val_injective, E, card_range]

theorem mass {k : Pair} (hk : valid L k) (v w : Sample N L) :
    (independent (fix k v)).p w =
    if index k v = index k w then (N:ℝ)^k false * (N:ℝ)^k true * (flat N L).p w else 0 := by
  simp only [index_eq hk]
  split
  next h =>
    let f (i : Slot L) : ℝ := if i.2.val < k i.1 then N else 1
    have e : ∏ i : Slot L, f i = (N:ℝ)^k false * (N:ℝ)^k true := by
      unfold f Slot
      rw [Fintype.prod_prod_type, Fintype.prod_bool]
      simp only [← prod_filter, prod_const,card_prefix (hk _)]
      ring
    rw [← e]
    unfold flat
    simp only [independent,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i.2.val < k i.1
    · simp [fix, f, hi, h i hi, uniform, NeZero.ne N]
    · simp [fix, f, hi]
  next h =>
    push_neg at h
    obtain ⟨i,hi,he⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [fix, hi, he])

theorem slice_mass {k : Pair} (hk : valid L k) (v : Sample N L) (f : Sample N L → ℝ) :
    (flat N L).mean (fun w => if index k v = index k w then f w else 0) =
    area N k * (independent (fix k v)).mean f := by
  rw [Law.mean,Law.mean,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [mass hk,area]
  split
  · have hN : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
    ring
  · simp

theorem law_index {k : Pair} (hk : valid L k) (f : ℕ × ℕ → ℝ) :
    (flat N L).mean (fun w => f (index k w)) =
      area N k * ∑ z ∈ univ.image (index k : Sample N L → _), f z := by
  let s := univ.image (index k : Sample N L → _)
  have he (w : Sample N L) : f (index k w) =
      ∑ z ∈ s, if z = index k w then f z else 0 := by
    have h : index k w ∈ s := mem_image_of_mem _ (mem_univ w)
    simp [h]
  conv_lhs => arg 2; ext w; rw [he w]
  rw [Law.mean]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  obtain ⟨v,_,rfl⟩ := mem_image.mp hz
  simpa only [Law.mean,← sum_mul,Law.total,one_mul] using
    slice_mass hk v (fun _ => f (index k v))

theorem all_cells {k : Pair} (hk : valid L k) :
    univ.image (index k : Sample N L → _) = cells N k := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun w _ => index_mem k w))
  have e := law_index (N := N) hk (fun _ => 1)
  rw [Law.const,sum_const,nsmul_eq_mul,mul_one,area] at e
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp at e
  rw [cells,card_product,card_range,card_range]
  exact_mod_cast e.le

theorem grid_mean {k : Pair} (hk : valid L k) (f : ℕ × ℕ → ℝ) :
    (flat N L).mean (fun w => f (index k w)) = area N k * ∑ z ∈ cells N k, f z :=
  (law_index hk f).trans (by rw [all_cells hk])

theorem average_pack {k : Pair} (hk : valid L k) (f : Sample N L → ℝ)
    (h : ∀ v, (independent (fix k v)).mean f ≤ 1) (s : Finset (ℕ × ℕ)) :
    (flat N L).mean (fun w => if index k w ∈ s then f w else 0) ≤ area N k * s.card := by
  have he (w : Sample N L) : (if index k w ∈ s then f w else 0) =
      ∑ z ∈ s, if z = index k w then f w else 0 := by simp
  conv_lhs => arg 2; ext w; rw [he w]
  rw [Law.mean, mul_comm (area _ _), ← nsmul_eq_mul,← sum_const]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  have hp : 0 ≤ area N k := by unfold area; positivity
  by_cases hz : z ∈ cells N k
  · rw [← all_cells hk] at hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    exact (slice_mass hk v f).le.trans (mul_le_of_le_one_right hp (h v))
  · have hne (w : Sample N L) : z ≠ index k w := by rintro rfl; exact hz (index_mem _ _)
    simpa [hne] using hp

end Quilt
end

/-! ## HankelAt -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def HankelAt (C : ℝ) (b : H2) : Prop :=
  ∀ f ∈ finitePoly, ∀ g : H2,
    ‖∫ t, onT f t * onT g t * conj (onT b t)‖ ≤ C * ‖f‖ * ‖g‖

theorem form_identity {f g v : H2} (hv : ∀ᵐ t, onT v t = onT f t * onT g t)
    (b : H2) :
    (∫ t, onT f t * onT g t * conj (onT b t)) = ⟪b,v⟫_ℂ := by
  rw [inner_formula]
  apply integral_congr_ae
  filter_upwards [hv] with t ht
  rw [ht]

end Bidisc.Merged
end

/-! ## BMOClosed -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

private def cauchyMap (d : Bool) (z : ℂ) := Ring.inverse (denom d z)

private theorem cauchyMap_diff (d : Bool) {z : ℂ} (h : ‖z‖ < 1) :
    DifferentiableAt ℂ (cauchyMap d) z := by
  have H : Differentiable ℂ (denom d) := by unfold denom; fun_prop
  exact (H z).inverse (denom_unit d h)

private theorem mixed_eq (p : ℂ × ℂ) (hp : p ∈ domain) (b : H2) :
    mixedDerivative b p =
      testLinear (inject b) (deriv (cauchyMap true) p.1 * deriv (cauchyMap false) p.2) := by
  let L := testLinear (inject b)
  have he (z : ℂ) : deriv (fun w : ℂ => extension (inject b) (z,w)) p.2 =
      L (cauchyMap true z * deriv (cauchyMap false) p.2) :=
    (L.hasFDerivAt.comp_hasDerivAt p.2
      ((cauchyMap_diff false hp.2).hasDerivAt.const_mul (cauchyMap true z))).deriv
  unfold mixedDerivative
  simp_rw [he]
  exact (L.hasFDerivAt.comp_hasDerivAt p.1
    ((cauchyMap_diff true hp.1).hasDerivAt.mul_const (deriv (cauchyMap false) p.2))).deriv

theorem mixedLinear (p : ℂ × ℂ) (hp : p ∈ domain) :
    ∃ L : H2 →L[ℂ] ℂ, ∀ b, mixedDerivative b p = L b :=
  ⟨(pairingC (deriv (cauchyMap true) p.1 * deriv (cauchyMap false) p.2)).comp incl,
    mixed_eq p hp⟩

theorem derivative_smul (p : ℂ × ℂ) (hp : p ∈ domain) (c : ℂ) (b : H2) :
    mixedDerivative (c • b) p = c * mixedDerivative b p := by
  obtain ⟨L,hL⟩ := mixedLinear p hp
  rw [hL,map_smul,hL,smul_eq_mul]

theorem mixed_cont (b : H2) : ContinuousOn (mixedDerivative b) domain := by
  have hc (d : Bool) : ContinuousOn (deriv (cauchyMap d)) {z | ‖z‖ < 1} :=
    (DifferentiableOn.deriv (fun _ hz => (cauchyMap_diff d hz).differentiableWithinAt)
      (isOpen_lt continuous_norm continuous_const)).continuousOn
  refine ContinuousOn.congr ?_ (fun p hp => mixed_eq p hp b)
  exact (testLinear (inject b)).continuous.comp_continuousOn
    (((hc true).comp continuous_fst.continuousOn (fun _ hp => hp.1)).mul
     ((hc false).comp continuous_snd.continuousOn (fun _ hp => hp.2)))

theorem tent_domain (U : Set Pair) : carlesonTent U ⊆ domain := by
  rintro p ⟨x,y,l,m,hl,hm,_,⟨t,_,r,hr,h₁⟩,⟨u,_,s,hs,h₂⟩⟩
  have h : 0 ≤ r := (sub_nonneg.mpr hl.2).trans hr.1
  have k : 0 ≤ s := (sub_nonneg.mpr hm.2).trans hs.1
  change ‖p.1‖ < 1 ∧ ‖p.2‖ < 1
  rw [h₁,h₂,norm_mul,norm_mul,phase_norm,phase_norm,mul_one,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg h,Real.norm_of_nonneg k]
  exact ⟨hr.2,hs.2⟩

theorem domain_meas : MeasurableSet domain :=
  ((isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)).measurableSet

theorem ae_tent (U : Set Pair) : ∀ᵐ p ∂volume.restrict (carlesonTent U), p ∈ domain :=
  (ae_restrict_mem domain_meas).filter_mono (ae_mono (Measure.restrict_mono_set _ (tent_domain U)))

def densityBMO (b : H2) (p : ℂ × ℂ) :=
  ENNReal.ofReal (‖mixedDerivative b p‖^2 * (1 - ‖p.1‖^2) * (1 - ‖p.2‖^2))

theorem density_meas (b : H2) (U : Set Pair) :
    AEMeasurable (densityBMO b) (volume.restrict (carlesonTent U)) := by
  have hc : ContinuousOn (densityBMO b) domain :=
    ENNReal.continuous_ofReal.comp_continuousOn ((((mixed_cont b).norm.pow 2).mul
      (continuous_const.sub (continuous_fst.norm.pow 2)).continuousOn).mul
        (continuous_const.sub (continuous_snd.norm.pow 2)).continuousOn)
  exact (hc.aemeasurable domain_meas).mono_measure (Measure.restrict_mono_set _ (tent_domain U))

end Bidisc.Merged
end

/-! ## BMOSigns -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem energy_smul (c : ℂ) (b : H2) (U : Set Pair) :
    productEnergy (c • b) U = ENNReal.ofReal (‖c‖^2) * productEnergy b U := by
  change _ = _ * (∫⁻ p in carlesonTent U, densityBMO b p)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_tent U] with p hp
  unfold densityBMO
  rw [derivative_smul p hp,norm_mul,mul_pow,← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

theorem energy_choice (a b : H2) (U : Set Pair) :
    productEnergy a U + productEnergy b U ≤ productEnergy (a+b) U ∨
    productEnergy a U + productEnergy b U ≤ productEnergy (a-b) U := by
  by_contra! h
  have H := ENNReal.add_lt_add h.1 h.2
  apply H.ne
  change (∫⁻ p in carlesonTent U, densityBMO (a+b) p) +
    (∫⁻ p in carlesonTent U, densityBMO (a-b) p) =
    ((∫⁻ p in carlesonTent U, densityBMO a p) + (∫⁻ p in carlesonTent U, densityBMO b p)) +
    ((∫⁻ p in carlesonTent U, densityBMO a p) + (∫⁻ p in carlesonTent U, densityBMO b p))
  rw [← lintegral_add_left' (density_meas _ _),← lintegral_add_left' (density_meas _ _),
    ← lintegral_add_left' ((density_meas _ _).add (density_meas _ _))]
  apply lintegral_congr_ae
  filter_upwards [ae_tent U] with p hp
  obtain ⟨L,hL⟩ := mixedLinear p hp
  have hx : 0 ≤ 1 - ‖p.1‖^2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hp.1.le)
  have hy : 0 ≤ 1 - ‖p.2‖^2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hp.2.le)
  unfold densityBMO
  rw [hL,hL,hL,hL,map_add,map_sub,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [← add_mul,← add_mul,← add_mul,← add_mul,← add_mul,← add_mul]
  simp only [sq,parallelogram_law_with_norm ℂ,two_mul]

theorem signed_energy {ι : Type} (I : Finset ι) (x : ι → H2) (U : Set Pair) :
    ∃ ε : ι → ℂ, (∀ i, ‖ε i‖ = 1) ∧
      (∑ i ∈ I, productEnergy (x i) U) ≤ productEnergy (∑ i ∈ I, ε i • x i) U := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => norm_one,by simp⟩
  | @insert j I hj ih =>
    obtain ⟨ε,hε,h⟩ := ih
    let a := ∑ i ∈ I, ε i • x i
    have H (z : ℂ) (hz : ‖z‖ = 1)
        (he : productEnergy a U + productEnergy (x j) U ≤ productEnergy (a + z • x j) U) :
        ∃ δ : ι → ℂ, (∀ i, ‖δ i‖ = 1) ∧
          (∑ i ∈ insert j I, productEnergy (x i) U) ≤
            productEnergy (∑ i ∈ insert j I, δ i • x i) U := by
      refine ⟨Function.update ε j z,?_,?_⟩
      · intro i
        by_cases hi : i = j
        · subst i; rw [Function.update_self,hz]
        · rw [Function.update_of_ne hi,hε]
      · have eq : ∑ i ∈ I, Function.update ε j z i • x i = a := by
          apply sum_congr rfl
          intro i hi
          rw [Function.update_of_ne (show i ≠ j from fun e => hj (e ▸ hi))]
        rw [sum_insert hj,sum_insert hj,Function.update_self,eq,add_comm,add_comm _ a]
        exact le_trans (add_le_add_right h _) he
    rcases energy_choice a (x j) U with h₁ | h₂
    · exact H 1 norm_one (by simpa using h₁)
    · exact H (-1) (by simp) (by simpa [sub_eq_add_neg] using h₂)

end Bidisc.Merged
end

/-! ## Reproducing -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Radial Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- The vector representing point evaluation on the Hilbert space of boundary values. -/
def kernelVector (z : Bidisk) : H2 := (InnerProductSpace.toDual ℂ H2).symm (functional z)

theorem kernel_inner (z : Bidisk) (v : H2) : ⟪kernelVector z,v⟫_ℂ = evalTwo v z :=
  InnerProductSpace.toDual_symm_apply

private theorem eq_of_basis {v w : H2}
    (h : ∀ i j, ⟪v,basis i j⟫_ℂ = ⟪w,basis i j⟫_ℂ) : v = w := by
  apply (InnerProductSpace.toDual ℂ H2).injective
  ext x : 1
  exact by_density (fun y => ⟪v,y⟫_ℂ = ⟪w,y⟫_ℂ)
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
    h (by simp) (by intro a b ha hb; rw [inner_add_right,inner_add_right,ha,hb])
    (by intro c a ha; rw [inner_smul_right,inner_smul_right,ha]) x

/-- Cancel the two geometric series by multiplying by the coordinate factors. -/
theorem kernel_cancel (z : Bidisk) :
    let v := kernelVector z - conj z.val.1 • axis true (kernelVector z)
    v - conj z.val.2 • axis false v = basis 0 0 := by
  let v := kernelVector z - conj z.val.1 • axis true (kernelVector z)
  have he (i j : ℕ) : ⟪v,basis i j⟫_ℂ = (0:ℂ)^i * z.val.2^j := by
    unfold v
    rw [inner_sub_left,kernel_inner,eval_basis,inner_smul_left,starRingEnd_self_apply]
    cases i with
    | zero =>
      rw [inner_eq_zero_symm.mp (first_z _ _)]
      ring
    | succ i =>
      rw [← axis_z,(axis true).inner_map_map,kernel_inner,eval_basis,pow_succ,pow_succ]
      ring
  change v - conj z.val.2 • axis false v = _
  apply eq_of_basis
  intro i j
  rw [inner_sub_left,he,inner_smul_left,starRingEnd_self_apply]
  cases j with
  | zero =>
    rw [inner_eq_zero_symm.mp (first_w _ _)]
    cases i with
    | zero => rw [inner_self_eq_norm_sq_to_K,actual_axes.unit]; norm_num
    | succ i => rw [basis_orth (Or.inl (by omega))]; simp
  | succ j =>
    rw [basis_orth (Or.inr (by omega)),← axis_w,(axis false).inner_map_map,he,pow_succ]
    ring

private theorem kernel_nonzero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    1 - conj a * b ≠ 0 := by
  apply norm_pos_iff.mp
  apply one_sub_pos
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb.le).trans_lt ha

theorem kernel_value (z p : Bidisk) :
    evalTwo (kernelVector z) p =
      (1 - conj z.val.1 * p.val.1)⁻¹ * (1 - conj z.val.2 * p.val.2)⁻¹ := by
  have he := congrArg (functional p) (kernel_cancel z)
  simp only [map_sub,map_smul,smul_eq_mul] at he
  have hf (v : H2) : functional p v = evalTwo v p := rfl
  simp only [hf, eval_shift, pointCoord, if_true,Bool.false_eq_true,if_false,
    eval_basis,pow_zero,one_mul] at he
  have h₁ := kernel_nonzero z.property.1 p.property.1
  have h₂ := kernel_nonzero z.property.2 p.property.2
  field_simp
  linear_combination he

private theorem kernel_deriv {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    HasDerivAt (fun x : ℂ => (1 - conj a * x)⁻¹) (conj a / (1 - conj a * b)^2) b := by
  simpa only [id_eq,mul_one,neg_neg] using
    (((hasDerivAt_id b).const_mul (conj a)).const_sub 1).inv (kernel_nonzero ha hb)

theorem kernel_mixed (z : Bidisk) (p : ℂ × ℂ) (h₁ : ‖p.1‖ < 1) (h₂ : ‖p.2‖ < 1) :
    mixedDerivative (kernelVector z) p =
      (conj z.val.1 / (1 - conj z.val.1 * p.1)^2) *
      (conj z.val.2 / (1 - conj z.val.2 * p.2)^2) := by
  unfold mixedDerivative
  apply HasDerivAt.deriv
  apply ((kernel_deriv z.property.1 h₁).mul_const _).congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h₁)] with x hx
  apply HasDerivAt.deriv
  apply ((kernel_deriv z.property.2 h₂).const_mul _).congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h₂)] with y hy
  let q : Bidisk := ⟨(x,y),hx,hy⟩
  exact (extension_eq _ q).trans (kernel_value z q)

end Bidisc.Merged
end

/-! ## SignedSampling -/

/-! A positive sampling estimate controls every unimodular choice of signs. -/
noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Finset
open scoped InnerProductSpace ComplexConjugate

theorem signed_sampling {ι : Type*} (I : Finset ι) (z : ι → Bidisk) (a : ι → ℝ)
    (K : ι → H2) {C : ℝ} (ha : ∀ i ∈ I, 0 ≤ a i)
    (hK : ∀ i ∈ I, ∀ v : H2, ⟪K i,v⟫_ℂ = evalTwo v (z i))
    (hs : ∀ f : H2, ∑ i ∈ I, a i * ‖evalTwo f (z i)‖^2 ≤ C * ‖f‖^2)
    (ε : ι → ℂ) (hε : ∀ i ∈ I, ‖ε i‖ = 1) :
    HankelAt C (∑ i ∈ I, ε i • ((a i : ℂ) • K i)) := by
  intro f hf g
  obtain ⟨v,hv,hev⟩ := product_lift f hf g
  rw [form_identity hv, sum_inner]
  let F (u : H2) (i : ι) := Real.sqrt (a i) * ‖evalTwo u (z i)‖
  have hF (u : H2) : ∑ i ∈ I, F u i ^ 2 ≤ C * ‖u‖^2 := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (hs u)
    intro i hi
    unfold F
    rw [mul_pow, Real.sq_sqrt (ha i hi)]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (le_trans (Real.sum_mul_le_sqrt_mul_sqrt I
    (F f) (F g)) ?_)
  · intro i hi
    rw [inner_smul_left, inner_smul_left, hK i hi, hev]
    simp only [norm_mul, Complex.norm_conj, hε i hi, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (ha i hi), F]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (ha i hi)]
  · refine (mul_le_mul (Real.sqrt_le_sqrt (hF f)) (Real.sqrt_le_sqrt (hF g))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    rcases (norm_nonneg f).eq_or_lt with h | h
    · simp [← h]
    have hC := nonneg_of_mul_nonneg_left
      ((sum_nonneg (fun _ _ => sq_nonneg _)).trans (hF f)) (pow_pos h 2)
    rw [Real.sqrt_mul hC, Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg f),
      Real.sqrt_sq (norm_nonneg g), mul_mul_mul_comm, Real.mul_self_sqrt hC, mul_assoc]
end Bidisc.Merged
end

/-! ## Paths -/

/-! Express the counted multiplicity as a sum over all paths of length n. -/
namespace Quilt
open Finset
noncomputable section
open scoped Classical

def paths : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (paths n).image (List.cons false) ∪ (paths n).image (List.cons true)

variable {n : ℕ} {p : List Bool}

@[simp] theorem mem_paths : p ∈ paths n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [paths]
  | succ n ih =>
    cases p with
    | nil => simp [paths]
    | cons b p => cases b <;> simp [paths,ih]

theorem sum_paths (f : List Bool → ℝ) (n : ℕ) :
    ∑ p ∈ paths (n+1), f p = (∑ p ∈ paths n, f (false :: p)) +
      ∑ p ∈ paths n, f (true :: p) := by
  rw [paths, sum_union, sum_image List.cons_injective.injOn, sum_image List.cons_injective.injOn]
  exact disjoint_left.mpr fun _ hp hq => by
    obtain ⟨_,_,rfl⟩ := mem_image.mp hp
    simp at hq

theorem paths_card (n : ℕ) : (paths n).card = 2^n := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths, card_union_of_disjoint, card_image_of_injective _ List.cons_injective,
      card_image_of_injective _ List.cons_injective, ih, pow_succ]
    · omega
    · exact disjoint_left.mpr fun _ hp hq => by
        obtain ⟨_,_,rfl⟩ := mem_image.mp hp
        simp at hq

def leaf (n : ℕ) (p : List Bool) : Pair := fun d => rank d (n+1) (p ++ [false])

theorem leaf_sum (hp : p.length = n) :
    leaf n p false + leaf n p true = size (n+1)+n :=
  leaf_area (a := p ++ [false]) (by simp [hp])

theorem leaf_lt (hp : p.length = n) (d : Bool) : leaf n p d < size (n+1) :=
  rank_lt d (a := p ++ [false]) (by simp [hp])

theorem leaf_injective {p' : List Bool} (hp : p.length = n) (hp' : p'.length = n)
    (d : Bool) (h : leaf n p d = leaf n p' d) : p = p' := by
  have hh := (rank_inj d (a := p ++ [false]) (b := p' ++ [false])
    (n := n+1) (by simp [hp]) (by simp [hp'])).mp h
  exact List.append_cancel_right hh

variable {A : Type} [Fintype A] [Nonempty A] {L : ℕ} (G : Gate A)

private def accepts (n : ℕ) (u : Pair) (p : List Bool) (w : Point A L) :=
  ∀ v : List Bool, v <+: p → v ≠ [] → event G (fun d => u d + rank d (n+1) v) w = 1

private def accepted (n : ℕ) (u : Pair) (p : List Bool) (w : Point A L) : ℝ :=
  if accepts G n u p w then 1 else 0

def success (n : ℕ) (p : List Bool) (w : Point A L) : ℝ := accepted G n 0 p w

theorem success_iff (n : ℕ) (p : List Bool) (w : Point A L) :
    success G n p w = 1 ↔ ∀ v : List Bool, v <+: p → v ≠ [] →
      event G (fun d => rank d (n+1) v) w = 1 := by
  simp [success,accepted,accepts]

theorem success_indicator (n : ℕ) (p : List Bool) (w : Point A L) :
    success G n p w = 0 ∨ success G n p w = 1 := by
  unfold success accepted
  split <;> simp

theorem success_reads (hp : p.length = n) :
    Reads (fun i : Slot L => i.2.val < leaf n p i.1) (success G n p) := by
  intro w w' he
  have ht (v : List Bool) (hv : v <+: p) (d : Bool) :
      rank d (n+1) v < leaf n p d := by
    have h₁ := hv.length_le
    have h₂ : (p ++ [false]).length = n+1 := by simp [hp]
    have hn : v ≠ p ++ [false] := fun e => by rw [e,h₂] at h₁; omega
    have h := (lt_both (a := v) (by omega) h₂.le).mpr
      ⟨hv.trans (List.prefix_append p _),hn⟩
    cases d
    · exact h.1
    · exact h.2
  have he' (v : List Bool) (hv : v <+: p) (d : Bool) :
      w (slot L (fun c => rank c (n+1) v) d) =
      w' (slot L (fun c => rank c (n+1) v) d) :=
    he _ (lt_of_le_of_lt (Nat.mod_le _ _) (ht v hv d))
  have ee (v : List Bool) (hv : v <+: p) :
      event G (fun d => rank d (n+1) v) w =
      event G (fun d => rank d (n+1) v) w' := by
    unfold event
    rw [he' v hv,he' v hv]
  have e : success G n p w = 1 ↔ success G n p w' = 1 := by
    rw [success_iff,success_iff]
    exact ⟨fun h v hv hn => (ee v hv).symm.trans (h v hv hn),
      fun h v hv hn => (ee v hv).trans (h v hv hn)⟩
  rcases success_indicator G n p w with h|h
  · rcases success_indicator G n p w' with h'|h'
    · exact h.trans h'.symm
    · exact (zero_ne_one (h.symm.trans (e.mpr h'))).elim
  · exact h.trans (e.mp h).symm

private theorem accepts_cons (n : ℕ) (u : Pair) (b : Bool) (p : List Bool) (w : Point A L) :
    accepts G (n+1) u (b :: p) w ↔
      event G (child n u b) w = 1 ∧ accepts G n (child n u b) p w := by
  have e (v : List Bool) :
      (fun d => u d + rank d (n+1+1) (b :: v)) =
      (fun d => child n u b d + rank d (n+1) v) := by
    funext d
    simp [child,rank,add_assoc]
  have e' : (fun d => u d + rank d (n+1+1) [b]) = child n u b := by
    rw [e]
    simp [rank_nil]
  constructor
  · intro h
    constructor
    · rw [← e']
      exact h _ (List.cons_prefix_cons.mpr ⟨rfl,List.nil_prefix⟩) (by simp)
    · intro v hv hn
      rw [← e]
      exact h _ (List.cons_prefix_cons.mpr ⟨rfl,hv⟩) (by simp)
  · rintro ⟨h,h'⟩ v hv hn
    cases v with
    | nil => contradiction
    | cons c v =>
      obtain ⟨rfl,hv⟩ := List.cons_prefix_cons.mp hv
      by_cases he : v = []
      · subst v
        rw [e']
        exact h
      · rw [e]
        exact h' v (List.cons_prefix_cons.mp hv).2 he

private theorem accepted_cons (n : ℕ) (u : Pair) (b : Bool) (p : List Bool) (w : Point A L) :
    accepted G (n+1) u (b :: p) w = event G (child n u b) w *
      accepted G n (child n u b) p w := by
  have h : event G (child n u b) w = 0 ∨ event G (child n u b) w = 1 := G.indicator _ _
  rcases h with h | h <;> simp [accepted,accepts_cons,h]

private theorem count_sum_shift (k : Pair) (n : ℕ) (u : Pair) (w : Point A L) :
    count G k n u w = ∑ p ∈ paths n,
      if Fits k (u + leaf n p) then accepted G n u p w else 0 := by
  induction n generalizing u with
  | zero =>
    have hu : u + leaf 0 [] = (fun d => u d + if d then 2 else 1) := by
      funext d
      cases d <;> rfl
    have ha : accepts G 0 u [] w := fun v hv hn => (hn (List.prefix_nil.mp hv)).elim
    simp [count,paths,hu,accepted,ha]
  | succ n ih =>
    have e (b : Bool) (v : List Bool) : u + leaf (n+1) (b :: v) = child n u b + leaf n v := by
      funext d
      simp [leaf,child,rank,add_assoc]
    rw [count,sum_paths,ih,ih,mul_sum,mul_sum]
    simp only [e, accepted_cons, mul_ite, mul_zero]

theorem count_sum (k : Pair) (n : ℕ) (w : Point A L) :
    count G k n 0 w = ∑ p ∈ paths n, if Fits k (leaf n p) then success G n p w else 0 := by
  simpa only [zero_add,success] using count_sum_shift G k n 0 w

end
end Quilt

/-! ## Dyadic -/

noncomputable section
namespace Quilt
open Finset
variable {N L : ℕ} [NeZero N]

def parent (N : ℕ) (k j : Pair) (z : ℕ × ℕ) :=
  (z.1 / N^(j false-k false),z.2 / N^(j true-k true))

def depths (m : ℕ) (k : Pair) : Pair := fun b => m * k b

omit [NeZero N] in
theorem index_parent {k j : Pair} (h : Fits k j) (w : Sample N L) :
    parent N k j (index j w) = index k w :=
  Prod.ext (code_div _ _ (h false)) (code_div _ _ (h true))

theorem parent_comp (N : ℕ) {a k j : Pair} (h : Fits a k) (t : Fits k j) (z : ℕ × ℕ) :
    parent N a k (parent N k j z) = parent N a j z := by
  have H (b : Bool) : j b-k b+(k b-a b) = j b-a b := by have := h b; have := t b; omega
  simp only [parent,Nat.div_div_eq_div_mul,← pow_add,H]

theorem parent_power (m : ℕ) (k j : Pair) (z : ℕ × ℕ) :
    parent 2 (depths m k) (depths m j) z = parent (2^m) k j z := by
  simp only [parent, depths, ← Nat.mul_sub, pow_mul]

variable {m : ℕ}
def cut (m : ℕ) (a : Pair) : Pair := fun b => (a b + (m-1)) / m

theorem cut_iff (hm : 0 < m) (a j : Pair) :
    Fits (cut m a) j ↔ Fits a (depths m j) := by
  have H (b : Bool) : cut m a b ≤ j b ↔ a b ≤ depths m j b := by
    unfold depths cut
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hm,Nat.succ_mul,Nat.mul_comm (j b)]
    omega
  exact forall_congr' H

theorem cut_fits (hm : 0 < m) (a : Pair) : Fits a (depths m (cut m a)) :=
  (cut_iff hm _ _).mp (fun _ => le_rfl)

def children (a b : Pair) (z : ℕ × ℕ) :=
  let u := 2^(b false-a false)
  let v := 2^(b true-a true)
  Ico (z.1*u) ((z.1+1)*u) ×ˢ Ico (z.2*v) ((z.2+1)*v)

theorem mem_children (a b : Pair) (z x : ℕ × ℕ) :
    x ∈ children a b z ↔ z = parent 2 a b x := by
  have h (r i j : ℕ) : i ∈ Ico (j*2^r) ((j+1)*2^r) ↔ j = i / 2^r := by
    rw [mem_Ico,← Nat.le_div_iff_mul_le (by positivity),← Nat.div_lt_iff_lt_mul (by positivity)]
    omega
  simp only [children,mem_product,h,parent,Prod.mk.injEq,Prod.ext_iff]

theorem children_area {a j : Pair} (h : Fits a (depths m j)) (z : ℕ × ℕ) :
    area (2^m) j * ((children a (depths m j) z).card : ℝ) = area 2 a := by
  have h1 (u v : ℕ) : (Ico (u*v) ((u+1)*v)).card = v := by simp [Nat.card_Ico, Nat.succ_mul]
  simp only [children,card_product,h1,area,depths]
  push_cast
  have H (b : Bool) : (2:ℝ)^(m*j b-a b) * 2^a b = (2^m:ℝ)^j b := by
    rw [← pow_add,Nat.sub_add_cancel (show a b ≤ m*j b from h b),pow_mul]
  rw [← H,← H]
  field_simp
  ring

end Quilt
end

/-! ## Area -/

/-! Identification of the finite areas with Lebesgue measure on the unit square. -/
namespace Quilt
open MeasureTheory
noncomputable section

def side (N k i : ℕ) := Set.Ico ((i:ℝ) / N^k) (((i:ℝ)+1) / N^k)
def box (N : ℕ) (k : Pair) (z : ℕ × ℕ) :=
  side N (k false) z.1 ×ˢ side N (k true) z.2
def cellAt (N : ℕ) (k : Pair) (x : ℝ × ℝ) :=
  (⌊x.1 * (N:ℝ)^(k false)⌋₊,⌊x.2 * (N:ℝ)^(k true)⌋₊)

variable {N n : ℕ} [NeZero N] {k j : Pair} {z : ℕ × ℕ} {x : ℝ × ℝ}

theorem mem_side {i r : ℕ} {t : ℝ} :
    t ∈ side N r i ↔ 0 ≤ t ∧ ⌊t * (N:ℝ)^r⌋₊ = i := by
  have hN := NeZero.pos N
  have hp : 0 < (N:ℝ)^r := by positivity
  rw [side,Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp]
  constructor
  · intro h
    have ht : 0 ≤ t := (show (0:ℝ) ≤ (i:ℝ) / N^r by positivity).trans
      ((div_le_iff₀ hp).mpr h.1)
    exact ⟨ht,(Nat.floor_eq_iff (mul_nonneg ht hp.le)).mpr h⟩
  · rintro ⟨ht,h⟩
    exact (Nat.floor_eq_iff (mul_nonneg ht hp.le)).mp h

theorem mem_box : x ∈ box N k z ↔ (0 ≤ x.1 ∧ 0 ≤ x.2) ∧ cellAt N k x = z := by
  simp only [box, Set.mem_prod, mem_side, cellAt, Prod.ext_iff]
  tauto

theorem box_volume (N : ℕ) (k : Pair) (z : ℕ × ℕ) :
    volume (box N k z) = ENNReal.ofReal (area N k) := by
  change (volume.prod volume) _ = _
  rw [box,Measure.prod_prod,side,side,Real.volume_Ico,Real.volume_Ico,
    ← ENNReal.ofReal_mul]
  · congr 1
    unfold area
    rw [← sub_div,← sub_div,add_sub_cancel_left,add_sub_cancel_left,
      one_div,one_div,mul_inv]
  · rw [← sub_div,add_sub_cancel_left]
    positivity

theorem box_area (N : ℕ) (k : Pair) (z : ℕ × ℕ) :
    volume.real (box N k z) = area N k := by
  rw [Measure.real,box_volume,ENNReal.toReal_ofReal (by unfold area; positivity)]

theorem cellAt_parent (N : ℕ) (h : Fits k j) (x : ℝ × ℝ) [NeZero N] :
    parent N k j (cellAt N j x) = cellAt N k x := by
  have hN := NeZero.pos N
  have aux (t : ℝ) (b : Bool) :
      ⌊t * (N:ℝ)^j b⌋₊ / N^(j b-k b) = ⌊t * (N:ℝ)^k b⌋₊ := by
    rw [← Nat.floor_div_natCast,Nat.cast_pow]
    congr 1
    apply (div_eq_iff (by positivity : (N:ℝ)^(j b-k b) ≠ 0)).mpr
    rw [mul_assoc, ← pow_add,Nat.add_sub_of_le (h b)]
  exact Prod.ext (aux _ false) (aux _ true)

theorem cellAt_mem (hx : x ∈ box N k z) (hz : z ∈ cells N k) (j : Pair) :
    cellAt N j x ∈ cells N j := by
  have hN := NeZero.pos N
  have aux {i r : ℕ} {t : ℝ} (ht : t ∈ side N r i) (hi : i < N^r) (s : ℕ) :
      ⌊t * (N:ℝ)^s⌋₊ < N^s := by
    have hn := (mem_side.mp ht).1
    have he : (i:ℝ)+1 ≤ (N:ℝ)^r := by exact_mod_cast hi
    have hu : t < 1 := ht.2.trans_le ((div_le_one (by positivity)).mpr he)
    rw [Nat.floor_lt (by positivity),Nat.cast_pow]
    exact mul_lt_of_lt_one_left (by positivity) hu
  simp only [cells,Finset.mem_product,Finset.mem_range] at hz ⊢
  exact ⟨aux hx.1 hz.1 _,aux hx.2 hz.2 _⟩

theorem volume_boxes (N : ℕ) [NeZero N] (k : Pair) (s : Finset (ℕ × ℕ)) :
    volume.real (⋃ z ∈ s, box N k z) = area N k * (s.card : ℝ) := by
  have hd : (s : Set (ℕ × ℕ)).PairwiseDisjoint (box N k) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun _ ha hb =>
      hab ((mem_box.mp ha).2.symm.trans (mem_box.mp hb).2)
  have hm (z : ℕ × ℕ) (_ : z ∈ s) : MeasurableSet (box N k z) :=
    measurableSet_Ico.prod measurableSet_Ico
  rw [Measure.real,measure_biUnion_finset hd hm]
  simp only [box_volume,Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ area N k by unfold area; positivity),mul_comm]

theorem volume_union (j : Pair) (selected : List Bool → Finset (ℕ × ℕ))
    (hj : ∀ p ∈ paths n, Fits (leaf n p) j)
    (hs : ∀ p ∈ paths n, selected p ⊆ cells N (leaf n p)) :
    volume.real (⋃ p ∈ paths n, ⋃ z ∈ selected p, box N (leaf n p) z) =
    area N j * (((cells N j).filter fun z =>
      ∃ p ∈ paths n, parent N (leaf n p) j z ∈ selected p).card : ℝ) := by
  rw [← volume_boxes]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter]
  constructor
  · rintro ⟨p,hp,z,hz,hx⟩
    have h := mem_box.mp hx
    refine ⟨cellAt N j x,⟨cellAt_mem hx (hs p hp hz) j,p,hp,?_⟩,mem_box.mpr ⟨h.1,rfl⟩⟩
    rwa [cellAt_parent N (hj p hp),h.2]
  · rintro ⟨z,⟨_,p,hp,hz⟩,hx⟩
    have h := mem_box.mp hx
    exact ⟨p,hp,_,hz,mem_box.mpr ⟨h.1,by rw [← h.2,cellAt_parent N (hj p hp)]⟩⟩

end
end Quilt

/-! ## Selection -/

noncomputable section
namespace Quilt
open Finset
variable {N L : ℕ} [NeZero N]

open scoped Classical
variable {n : ℕ} {p : List Bool} (G : Gate (Fin N))

def chosen (L n : ℕ) (p : List Bool) : Finset (ℕ × ℕ) :=
  (univ.filter fun w : Sample N L => success G n p w = 1).image (index (leaf n p))

theorem chosen_subset (L n : ℕ) (p : List Bool) :
    chosen G L n p ⊆ cells N (leaf n p) :=
  image_subset_iff.mpr (fun _ _ => index_mem _ _)

theorem legal (h : Inside L n 0) (hp : p ∈ paths n) : valid L (leaf n p) := by
  intro b
  have H := h b
  simp at H
  exact ((leaf_lt (mem_paths.mp hp) b).le).trans H

theorem chosen_iff (h : Inside L n 0) (hp : p ∈ paths n) (w : Sample N L) :
    index (leaf n p) w ∈ chosen G L n p ↔ success G n p w = 1 := by
  constructor
  · intro hx
    obtain ⟨v,hv,he⟩ := mem_image.mp hx
    rw [← success_reads G (mem_paths.mp hp) v w ((index_eq (legal h hp) v w).mp he)]
    exact (mem_filter.mp hv).2
  · exact fun he => mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

theorem success_eq (h : Inside L n 0) (hp : p ∈ paths n) (w : Sample N L) :
    success G n p w = if index (leaf n p) w ∈ chosen G L n p then 1 else 0 := by
  split
  next ht => exact (chosen_iff G h hp w).mp ht
  next ht => exact (success_indicator G n p w).resolve_right (mt (chosen_iff G h hp w).mpr ht)

theorem mean_paths (P : Law (Sample N L)) (k : Pair) (f : Sample N L → Prop)
    [DecidablePred f] :
    P.mean (fun w => if f w then count G k n 0 w else 0) =
    ∑ p ∈ paths n, if Fits k (leaf n p) then
      P.mean (fun w => if f w then success G n p w else 0) else 0 := by
  have e (w : Sample N L) : (if f w then count G k n 0 w else 0) =
      ∑ p ∈ paths n, if Fits k (leaf n p) then (if f w then success G n p w else 0) else 0 := by
    by_cases hw : f w <;> simp [hw,count_sum]
  simp only [Law.mean,e,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases hp : Fits k (leaf n p) <;> simp [hp]

theorem selected_mass (h : Inside L n 0) :
    (∑ p ∈ paths n, area N (leaf n p) * ((chosen G L n p).card : ℝ)) = 1 := by
  have E := mean_paths (n := n) G (flat N L) 0 (fun _ => True)
  have he (j : Pair) : Fits 0 j := fun b => Nat.zero_le _
  simp only [ite_true,he] at E
  refine Eq.trans ?_ (E.symm.trans (normalization G h))
  apply sum_congr rfl
  intro p hp
  have e := grid_mean (N := N) (legal h hp)
    (fun z => if z ∈ chosen G L n p then 1 else 0)
  simp only [← success_eq G h hp, sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr (chosen_subset G L n p)] at e
  exact e.symm

def packed (m n : ℕ) (s : List Bool → Finset (ℕ × ℕ)) : Prop :=
  ∀ (a : Pair) (z : ℕ × ℕ),
    (∑ p ∈ paths n, if Fits a (depths m (leaf n p)) then
      area (2^m) (leaf n p) * (((s p).filter fun x =>
        z = parent 2 a (depths m (leaf n p)) x).card : ℝ) else 0) ≤ area 2 a

omit [NeZero N] in
theorem pack_one {m : ℕ} (hm : 0 < m) (H : Gate (Fin (2^m))) (h : Inside L n 0)
    (hp : p ∈ paths n) (a : Pair) (z : ℕ × ℕ) (he : Fits (cut m a) (leaf n p)) :
    area (2^m) (leaf n p) * (((chosen H L n p).filter fun x =>
      z = parent 2 a (depths m (leaf n p)) x).card : ℝ) =
    (flat (2^m) L).mean (fun w => if index (cut m a) w ∈ children a (depths m (cut m a)) z
      then success H n p w else 0) := by
  let j := leaf n p
  let s := (chosen H L n p).filter (fun x => z = parent 2 a (depths m j) x)
  have hs : s ⊆ cells (2^m) j := (filter_subset _ _).trans (chosen_subset _ _ _ _)
  have e := grid_mean (N := 2^m) (legal h hp) (fun x => if x ∈ s then 1 else 0)
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs] at e
  refine e.symm.trans ?_
  congr 1
  funext w
  have E := parent_comp 2 (cut_fits hm a) (j := depths m j)
    (fun b => Nat.mul_le_mul_left m (he b)) (index j w)
  rw [parent_power, index_parent he] at E
  simp only [mem_children,E,success_eq H h hp,s,mem_filter,j]
  split_ifs <;> tauto

theorem selected_pack {m : ℕ} (hm : 0 < m) (H : Gate (Fin (2^m))) (h : Inside L n 0) :
    packed m n (chosen H L n) := by
  intro a z
  let k := cut m a
  let s := children a (depths m k) z
  by_cases hk : valid L k
  · have E := average_pack (N := 2^m) hk (count H k n 0)
      (fun v => packing H h (fix_free k v)) s
    rw [children_area (cut_fits hm a),mean_paths] at E
    apply le_of_eq_of_le _ E
    apply sum_congr rfl
    intro p hp
    by_cases he : Fits k (leaf n p)
    · rw [if_pos he,if_pos ((cut_iff hm a _).mp he)]
      exact pack_one hm H h hp a z he
    · rw [if_neg he,if_neg (mt (cut_iff hm a _).mpr he)]
  · rw [sum_eq_zero]
    · unfold area; positivity
    intro p hp
    exact if_neg fun he => hk (fun b => ((cut_iff hm _ _).mpr he b).trans (legal h hp b))

theorem selected_union (h : Inside L n 0) (j : Pair) (hj : valid L j)
    (he : ∀ p ∈ paths n, Fits (leaf n p) j) :
    area N j * (((cells N j).filter fun z =>
      ∃ p ∈ paths n, parent N (leaf n p) j z ∈ chosen G L n p).card : ℝ) ≤
      4 / ((n:ℝ)+4) := by
  have E := grid_mean (N := N) hj (fun z => if
    ∃ p ∈ paths n, parent N (leaf n p) j z ∈ chosen G L n p then 1 else 0)
  rw [sum_boole] at E
  refine E.symm.le.trans (le_trans ?_ (union_bound G h))
  apply (flat N L).mono
  intro w
  unfold covered
  split
  next ht =>
    obtain ⟨p,hp,hz⟩ := ht
    rw [index_parent (he p hp)] at hz
    have H (q : List Bool) : Fits 0 (leaf n q) := fun _ => Nat.zero_le _
    rw [if_pos]
    rw [count_sum]
    simp only [H,ite_true]
    apply sum_pos' _ ⟨p,hp,by rw [(chosen_iff G h hp w).mp hz]; norm_num⟩
    intro q _
    rcases success_indicator G n q w with e|e <;> simp [e]
  next => split <;> simp

end Quilt
end

/-! ## GridFourier -/

noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def center (s k : ℕ) : UnitAddCircle := ↑(((k:ℝ)+1/2)/(s:ℝ))

theorem center_fourier_zero {s : ℕ} (hs : 0 < s) {j : ℤ} (hj : ¬ (s:ℤ) ∣ j) :
    ∑ k ∈ range s, fourier j (center s k) = 0 := by
  let c : ℂ := 2 * Real.pi * Complex.I
  let a := c * (j:ℂ) / s
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have he : Complex.exp a ≠ 1 := by
    intro h
    obtain ⟨n,h⟩ := Complex.exp_eq_one_iff.mp h
    change c * (j:ℂ) / s = (n:ℂ) * c at h
    have hh : (j:ℂ) = (s:ℂ) * n := by
      apply mul_left_cancel₀ hc
      rw [(div_eq_iff hn).mp h]
      ring
    exact hj ⟨n,by exact_mod_cast hh⟩
  have hp : Complex.exp a ^ s = 1 := by
    rw [← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
    refine ⟨j,?_⟩
    change (s:ℂ) * (c * j / s) = (j:ℂ) * c
    field_simp
    ring
  have hz : ∑ k ∈ range s, Complex.exp a ^ k = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr he)
    rw [geom_sum_mul,hp,sub_self]
  have eq (k : ℕ) : fourier j (center s k) = Complex.exp (a/2) * Complex.exp a ^ k := by
    rw [center,fourier_coe_apply,← Complex.exp_nat_mul,← Complex.exp_add]
    push_cast
    congr 1
    unfold a c
    ring
  simp_rw [eq]
  rw [← mul_sum,hz,mul_zero]

theorem center_fourier_zero_fin {s : ℕ} {j : ℤ} (hj : 0 < j.natAbs) (hk : j.natAbs < s) :
    ∑ k : Fin s, fourier j (center s k) = 0 := by
  rw [← Finset.sum_range (fun k => fourier j (center s k))]
  apply center_fourier_zero (by omega)
  intro h
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  omega
end Bidisc.Sampling
end

/-! ## TorusCover -/

/-! An open cover of the closed dyadic rectangles on the torus. -/
namespace Quilt
noncomputable section
open MeasureTheory Bidisc.Radial Bidisc.Merged Bidisc.Sampling
open scoped Bidisc.Angles
attribute [local instance] Real.fact_zero_lt_one

variable {N n L : ℕ} [NeZero N] {k : Pair} {z : ℕ × ℕ}

private def arcBall (s i : ℕ) :=
  Metric.closedBall (center s i) ((s : ℝ)⁻¹ / 2)

private theorem ball_volume (s i : ℕ) (hs : 0 < s) :
    volume (arcBall s i) = ENNReal.ofReal ((s:ℝ)⁻¹) := by
  have h := AddCircle.volume_closedBall 1 (x := center s i) ((s:ℝ)⁻¹/2)
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    min_eq_right (inv_le_one_of_one_le₀ (by exact_mod_cast hs))] at h
  exact h

private def tile (N : ℕ) (k : Pair) (z : ℕ × ℕ) : Set Bidisc.Angles.Pair :=
  Set.univ.pi (fun d => if d then arcBall (N^k false) z.1 else arcBall (N^k true) z.2)

private theorem tile_volume (k : Pair) (z : ℕ × ℕ) :
    volume (tile N k z) = ENNReal.ofReal (area N k) := by
  have hn := NeZero.pos N
  rw [tile,volume_pi,Measure.pi_pi,Fintype.prod_bool]
  simp only [Bool.false_eq_true,if_false,if_true,ball_volume _ _ (pow_pos hn _),area,
    Nat.cast_pow,mul_inv,ENNReal.ofReal_mul (by positivity : 0 ≤ ((N:ℝ)^k false)⁻¹)]

private theorem side_closure (r i : ℕ) (x : ℝ) :
    x ∈ closure (side N r i) ↔
      |x - (((i:ℝ)+1/2)/(↑(N^r) : ℝ))| ≤ ((↑(N^r) : ℝ)⁻¹)/2 := by
  have hn := NeZero.pos N
  have ht : (i:ℝ)/(N:ℝ)^r < ((i:ℝ)+1)/(N:ℝ)^r :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  rw [side,closure_Ico ht.ne,Set.mem_Icc,abs_le,Nat.cast_pow]
  simp only [div_eq_mul_inv]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem coe_ball {r i : ℕ} {x : ℝ} (hx : x ∈ closure (side N r i)) :
    (x : UnitAddCircle) ∈ arcBall (N^r) i := by
  have hn := NeZero.pos N
  have ht := (side_closure _ _ _).mp hx
  rw [arcBall,Metric.mem_closedBall,center,dist_eq_norm,← AddCircle.coe_sub]
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr]
  · exact ht
  · rw [abs_one]
    exact ht.trans (div_le_div_of_nonneg_right
      (inv_le_one_of_one_le₀ (by exact_mod_cast pow_pos hn r)) (by norm_num))

private theorem arc_lift {r i : ℕ} {s : UnitAddCircle}
    (hs : inArc (center (N^r) i) ((↑(N^r):ℝ)⁻¹) s) :
    ∃ x ∈ closure (side N r i), (x : UnitAddCircle) = s := by
  obtain ⟨a,ha,rfl⟩ := hs
  refine ⟨((i:ℝ)+1/2)/(↑(N^r):ℝ)+a, (side_closure _ _ _).mpr ?_,AddCircle.coe_add _ _ _⟩
  simpa only [add_sub_cancel_left] using ha

private theorem closed_tile {x : ℝ × ℝ} (hx : x ∈ closure (box N k z)) :
    axes x.1 x.2 ∈ tile N k z := by
  rw [box,closure_prod_eq] at hx
  intro b _
  cases b
  · exact coe_ball hx.2
  · exact coe_ball hx.1

private def active (G : Gate (Fin N)) (L n : ℕ) (j : Pair) :=
  (cells N j).filter fun z => ∃ p ∈ paths n, parent N (leaf n p) j z ∈ chosen G L n p

private theorem refine_box (G : Gate (Fin N)) (j : Pair)
    (hj : ∀ p ∈ paths n, Fits (leaf n p) j)
    {p : List Bool} (hp : p ∈ paths n) (hz : z ∈ chosen G L n p) :
    closure (box N (leaf n p) z) ⊆ ⋃ a ∈ active G L n j, closure (box N j a) := by
  apply closure_minimal
  · intro x hx
    apply Set.mem_iUnion₂.mpr
    have hc := cellAt_mem hx (chosen_subset G L n p hz) j
    refine ⟨cellAt N j x, Finset.mem_filter.mpr ⟨hc,p,hp,?_⟩,
      subset_closure (mem_box.mpr ⟨(mem_box.mp hx).1,rfl⟩)⟩
    rwa [cellAt_parent N (hj p hp),(mem_box.mp hx).2]
  · exact (active G L n j).finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closure)

theorem open_selected (G : Gate (Fin N)) (h : Inside L n 0) :
    ∃ U : Set Bidisc.Angles.Pair, IsOpen U ∧ volume U ≤ ENNReal.ofReal (5/((n:ℝ)+4)) ∧
      ∀ p ∈ paths n, ∀ z ∈ chosen G L n p, ∀ s t : UnitAddCircle,
        inArc (center (N^(leaf n p false)) z.1) ((↑(N^(leaf n p false)) : ℝ)⁻¹) s →
        inArc (center (N^(leaf n p true)) z.2) ((↑(N^(leaf n p true)) : ℝ)⁻¹) t →
        axes s t ∈ U := by
  let j : Pair := fun _ => L+1
  let S := active G L n j
  let V := ⋃ a ∈ S, tile N j a
  have hj : ∀ p ∈ paths n, Fits (leaf n p) j := fun _ hp => legal h hp
  have hv : volume V ≤ ENNReal.ofReal (4 / ((n:ℝ)+4)) := by
    refine le_trans (measure_biUnion_finset_le S (tile N j)) ?_
    simp only [tile_volume,Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ S.card)]
    rw [mul_comm]
    exact ENNReal.ofReal_le_ofReal (selected_union G h j (fun _ => le_rfl) hj)
  have he : volume V < ENNReal.ofReal (5/((n:ℝ)+4)) := hv.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (div_lt_div_of_pos_right (by norm_num) (by positivity)))
  obtain ⟨U,hVU,hU,hvol⟩ := V.exists_isOpen_lt_of_lt _ he
  refine ⟨U,hU,hvol.le,?_⟩
  intro p hp z hz s t hs ht
  obtain ⟨x,hx,rfl⟩ := arc_lift hs
  obtain ⟨y,hy,rfl⟩ := arc_lift ht
  have he' : (x,y) ∈ closure (box N (leaf n p) z) := by
    rw [box,closure_prod_eq]
    exact ⟨hx,hy⟩
  obtain ⟨a,ha,hm⟩ := Set.mem_iUnion₂.mp (refine_box G j hj hp hz he')
  exact hVU (Set.mem_iUnion₂.mpr ⟨a,ha,closed_tile hm⟩)

end
end Quilt

/-! ## Projection -/

/-! Transfer from the ordered model by localizing the Fourier coefficients.
The square estimate transfers directly, without a Hankel form. -/
noncomputable section
namespace Quilt.Transfer
open Finset
open scoped ComplexConjugate

section Fourier
variable {A X : Type*} [Fintype X] [DecidableEq A] (μ : ℝ) (χ : A → X → ℂ)

def synth (s : Finset A) (f : A → ℂ) (x : X) := ∑ a ∈ s, f a * χ a x
def coeff (g : X → ℂ) (b : A) := (μ:ℂ) * ∑ x, g x * conj (χ b x)

omit [DecidableEq A] in
theorem weighted_coeff (s : Finset A) (f : A → ℂ) (w : X → ℂ) (b : A) :
    coeff μ χ (fun x => w x * synth χ s f x) b =
      ∑ a ∈ s, (μ * ∑ x, w x * χ a x * conj (χ b x)) * f a := by
  simp only [coeff, synth, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring

theorem orth_coeff (s : Finset A) (f : A → ℂ) (b : A) (hb : b ∈ s)
    (ho : ∀ a ∈ s, (μ:ℂ) * ∑ x, χ a x * conj (χ b x) = if a=b then 1 else 0) :
    coeff μ χ (synth χ s f) b = f b := by
  have h := weighted_coeff μ χ s f (fun _ => 1) b
  simp only [one_mul] at h
  rw [h]
  refine Eq.trans (sum_congr rfl (fun a ha => congrArg (· * f a) (ho a ha))) ?_
  simp [ite_mul, hb]

omit [DecidableEq A] in
theorem pairing (s : Finset A) (f : A → ℂ) (g : X → ℂ) :
    (μ:ℂ) * ∑ x, g x * conj (synth χ s f x) =
      ∑ a ∈ s, coeff μ χ g a * conj (f a) := by
  simp only [synth, map_sum, map_mul, coeff, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring

theorem parseval (s : Finset A) (f : A → ℂ)
    (ho : ∀ a ∈ s, ∀ b ∈ s, (μ:ℂ) * ∑ x, χ a x * conj (χ b x) = if a=b then 1 else 0) :
    μ * ∑ x, ‖synth χ s f x‖ ^ 2 = ∑ a ∈ s, ‖f a‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj']
  rw [pairing]
  exact sum_congr rfl fun a ha => by
    rw [orth_coeff μ χ s f a ha (fun b hb => ho b hb a ha)]

theorem bessel (s : Finset A) (g : X → ℂ) (hμ : 0 ≤ μ)
    (ho : ∀ a ∈ s, ∀ b ∈ s, (μ:ℂ) * ∑ x, χ a x * conj (χ b x) = if a=b then 1 else 0) :
    ∑ a ∈ s, ‖coeff μ χ g a‖^2 ≤ μ * ∑ x, ‖g x‖ ^ 2 := by
  let f := coeff μ χ g
  have h := congrArg Complex.re (pairing μ χ s f g)
  change ((μ:ℂ) * _).re = (∑ a ∈ s, f a * conj (f a)).re at h
  simp only [Complex.mul_conj, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, sum_sub_distrib] at h
  have hp := parseval μ χ s f ho
  have hn : 0 ≤ μ * ∑ x, Complex.normSq (g x - synth χ s f x) :=
    mul_nonneg hμ (sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  simp only [Complex.normSq_sub] at hn
  simp only [Complex.normSq_eq_norm_sq, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, Complex.mul_re] at hn
  change ∑ a ∈ s, ‖f a‖ ^ 2 ≤ _
  linarith
end Fourier
end Quilt.Transfer
end

/-! ## TreeAPI -/

noncomputable section
namespace Quilt.Ordered
open Finset
open scoped ComplexConjugate Classical

abbrev Path := List Bool
abbrev Vertex (n : ℕ) := {v : Path // v.length ≤ n}

instance verticesFinite (n : ℕ) : Fintype (Vertex n) :=
  Fintype.ofInjective
    (fun v => (⟨⟨v.1.length, Nat.lt_succ_of_le v.2⟩, ⟨v.1,rfl⟩⟩ :
      (d : Fin (n+1)) × List.Vector Bool d.val))
    (by intro a b h; exact Subtype.ext (congrArg (fun z => z.2.toList) h))

variable {n : ℕ} {I X : Type*}

def Positive (x : Path → ℕ) (a : Vertex n → ℤ) : Prop :=
  ∀ v, (∀ w, x v.val < x w.val → a w = 0) → 0 ≤ a v

def Q (x y : Path → ℕ) (α β : I → Vertex n → ℤ) (u : Path) (a : I) : Prop :=
  (∀ v, x u ≤ x v.val → α a v = 0) ∧ (∀ v, y u ≤ y v.val → β a v = 0)

def energy [Fintype X] (μ : ℝ) (W : Path → X → ℝ) (χ : I → X → ℂ) (u : Path)
    (s : Finset I) (f : I → ℂ) : ℝ :=
  μ * ∑ z : X, W u z * ‖∑ a ∈ s, f a * χ a z‖ ^ 2

def moment [Fintype X] (μ : ℝ) (W : Path → X → ℝ) (χ : I → X → ℂ) (u : Path)
    (a b : I) : ℂ :=
  (μ : ℂ) * ∑ z : X, (W u z : ℂ) * (χ a z * conj (χ b z))

/-- Fourier moments of weights restricted to a branch. -/
def Compression [Fintype X] (μ : ℝ) (W : Path → X → ℝ) (χ : I → X → ℂ)
    (s : Finset I) (α : I → Vertex n → ℤ) : Prop :=
  ∀ (u v : Path), v.length ≤ n → u <+: v → ∀ a ∈ s, ∀ b ∈ s,
    (∀ w : Vertex n, u <+: w.val → w.val <+: v → w.val ≠ v → α a w = α b w) →
    moment μ W χ v a b = ((1/2 : ℝ) ^ (v.length - u.length) : ℝ) *
      moment μ W χ u a b

end Quilt.Ordered
end

/-! ## DigitAPI -/

noncomputable section
namespace Quilt.Transfer
open Finset Ordered

abbrev A (n : ℕ) := Vertex n → ℤ
def B (n R : ℕ) : Finset (A n) :=
  Fintype.piFinset (fun _ : Vertex n => Icc (-(R:ℤ)) R)

variable {n : ℕ}
@[simp] theorem mem_B {a : A n} {R : ℕ} : a ∈ B n R ↔ ∀ v, |a v| ≤ (R:ℤ) := by
  simp [B, Fintype.mem_piFinset, abs_le]

def digit (i : Path → ℕ) (N : ℕ) (a : A n) : ℤ :=
  ∑ v : Vertex n, a v * (N:ℤ)^(i v.val)

def Φ (N : ℕ) (a : A n) : ℤ × ℤ :=
  (digit (x n) N a, -digit (y n) N a)
end Quilt.Transfer
end

/-! ## TransferDigits -/

/-! Digit separation for the two traversal orders. -/
noncomputable section
namespace Quilt.Transfer
open Finset Ordered
open scoped Classical

variable {n R D r N : ℕ}
def Large (n R N : ℕ) := 2 ≤ N ∧ 16 * Fintype.card (Vertex n) * (2 * R) < N

theorem sub_B {a b : A n} (ha : a ∈ B n r) (hb : b ∈ B n D) :
    a - b ∈ B n (r+D) := by
  refine mem_B.mpr fun v => (abs_sub _ _).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (mem_B.mp ha v) (mem_B.mp hb v)

theorem B_mono (h : r ≤ R) : B n r ⊆ B n R := by
  intro a ha
  exact mem_B.mpr fun v => (mem_B.mp ha v).trans (by exact_mod_cast h)

theorem digit_sub (i : Path → ℕ) (N : ℕ) (a b : A n) :
    digit i N (a-b) = digit i N a - digit i N b := by
  simp [digit, sub_mul, sum_sub_distrib]

theorem Φ_sub (N : ℕ) (a b : A n) : Φ N (a-b) = Φ N a - Φ N b := by
  ext <;> simp [Φ, digit_sub]
  ring

private theorem lower_sum (hl : Large n R N) (i : Path → ℕ)
    (a : A n) (ha : a ∈ B n (R+R)) (s : Finset (Vertex n)) (k : ℕ)
    (h : ∀ v ∈ s, k ≤ i v.val → a v = 0) :
    16 * |∑ v ∈ s, a v * (N:ℤ)^(i v.val)| < (N:ℤ)^k := by
  cases k with
  | zero =>
    rw [sum_eq_zero (fun v hv => by rw [h v hv (Nat.zero_le _), zero_mul])]
    simp
  | succ k =>
    have hN : 1 ≤ (N:ℤ) := by have := hl.1; omega
    have hsum : ∑ v ∈ s, |a v * (N:ℤ)^(i v.val)| ≤ s.card • ((↑(2*R:ℕ) : ℤ) * (N:ℤ)^k) := by
      refine sum_le_card_nsmul _ _ _ fun v hv => ?_
      by_cases hk : k+1 ≤ i v.val
      · rw [h v hv hk, zero_mul, abs_zero]
        positivity
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (N:ℤ) ^ i v.val by positivity)]
      exact mul_le_mul (by have := mem_B.mp ha v; omega)
        (pow_le_pow_right₀ hN (by omega)) (by positivity) (by positivity)
    have hlt : 16 * (s.card:ℤ) * (↑(2*R:ℕ) : ℤ) < (N:ℤ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16
        (Finset.card_le_univ s))) hl.2
    have hpos : 0 < (N:ℤ) := by omega
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((abs_sum_le_sum_abs _ _).trans hsum) (by decide : (0:ℤ) ≤ 16)) ?_
    rw [nsmul_eq_mul, pow_succ]
    convert mul_lt_mul_of_pos_right hlt (pow_pos hpos k) using 1 <;> ring

theorem tail (hl : Large n R N) (i : Path → ℕ)
    (a : A n) (ha : a ∈ B n (R+R)) (k : ℕ) (h : ∀ v, k ≤ i v.val → a v = 0) :
    16 * |digit i N a| < (N:ℤ)^k :=
  lower_sum hl i a ha univ k fun v _ => h v

theorem last_digit (hl : Large n R N) (d : Bool)
    (a : A n) (ha : a ∈ B n (R+R)) (v : Vertex n)
    (h : ∀ w : Vertex n, rank d n v.val < rank d n w.val → a w = 0) :
    16 * |digit (rank d n) N a - a v * (N:ℤ)^rank d n v.val| < (N:ℤ)^rank d n v.val := by
  unfold digit
  rw [← sum_erase_add _ _ (mem_univ v), add_sub_cancel_right]
  refine lower_sum hl _ _ ha _ _ ?_
  intro w hw hle
  apply h
  refine lt_of_le_of_ne hle fun e => (mem_erase.mp hw).1 ?_
  exact Subtype.ext ((rank_inj d v.2 w.2).mp e).symm

theorem positive (hl : Large n R N) (d : Bool) (a : A n)
    (ha : a ∈ B n (R+R)) (h : 0 ≤ digit (rank d n) N a) :
    Positive (rank d n) a := by
  intro v hv
  have hrem := last_digit hl d a ha v hv
  by_contra! hneg
  have hm := mul_le_mul_of_nonneg_right (show a v ≤ -1 by omega)
    (show 0 ≤ (N:ℤ)^rank d n v.val by positivity)
  have hnn : 0 ≤ (N:ℤ)^rank d n v.val := by positivity
  have := le_abs_self (digit (rank d n) N a - a v * (N:ℤ)^rank d n v.val)
  omega

theorem small (hl : Large n R N) (d : Bool) (a : A n)
    (ha : a ∈ B n (R+R)) (k : ℕ) (h : 0 ≤ digit (rank d n) N a)
    (hs : 8 * digit (rank d n) N a < (N:ℤ)^k) :
    ∀ v, k ≤ rank d n v.val → a v = 0 := by
  intro v hv
  by_contra hne
  obtain ⟨w, hw, hmax⟩ := exists_max_image
    (univ.filter (fun t => a t ≠ 0)) (fun t => rank d n t.val)
    ⟨v, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  have hw' : ∀ u : Vertex n, rank d n w.val < rank d n u.val → a u = 0 := by
    intro u hu
    by_contra hh
    exact (not_lt.mpr (hmax _ (mem_filter.mpr ⟨mem_univ _, hh⟩))) hu
  have hrem := last_digit hl d a ha w hw'
  have hN : 1 ≤ (N:ℤ) := by have := hl.1; omega
  have hpow := pow_le_pow_right₀ hN (hv.trans (hmax _ (mem_filter.mpr ⟨mem_univ _, hne⟩)))
  have hp := positive hl d a ha h w hw'
  have hne' := (mem_filter.mp hw).2
  have hm := mul_le_mul_of_nonneg_right (show 1 ≤ a w by omega)
    (show 0 ≤ (N:ℤ)^rank d n w.val by positivity)
  have := neg_le_abs (digit (rank d n) N a - a w * (N:ℤ)^rank d n w.val)
  omega
end Quilt.Transfer
end

/-! ## Shell -/

/-! Local comparison of rectangular cutoffs with the ordered projections.
If the two projections differ, every retained frequency lies in one shell. -/
noncomputable section
namespace Quilt.Transfer
open Finset Ordered
open scoped Classical
variable {n R r D N : ℕ}

abbrev rect (n N : ℕ) (l : Path) (p : ℤ × ℤ) :=
  8 * p.1 < (N:ℤ)^x n l ∧ 8 * p.2 < (N:ℤ)^y n l

def strip (N : ℕ) (j : ℕ) (p : ℤ) := 8 * p < (N:ℤ)^j ∧ (N:ℤ)^j ≤ 16 * p

def shell (n N : ℕ) (l : Path) (p : ℤ × ℤ) :=
  strip N (x n l) p.1 ∨ strip N (y n l) p.2

private theorem strip_same {i j : ℕ} {p : ℤ} (hN : 2 ≤ N)
    (hi : strip N i p) (hj : strip N j p) : i ≤ j := by
  by_contra! h
  have hN' : (2:ℤ) ≤ N := by exact_mod_cast hN
  have hp := pow_le_pow_right₀ (show 1 ≤ (N:ℤ) by omega) (show j+1 ≤ i from h)
  rw [pow_succ] at hp
  have := mul_le_mul_of_nonneg_left hN' (show 0 ≤ (N:ℤ)^j by positivity)
  have := hi.2
  have := hj.1
  omega

theorem shell_card (L : Finset Path) (hL : ∀ l ∈ L, l.length = n)
    (hN : 2 ≤ N) (p : ℤ × ℤ) : #(L.filter (fun l => shell n N l p)) ≤ 2 := by
  have h (d : Bool) (z : ℤ) : #(L.filter (fun l => strip N (rank d n l) z)) ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨hu₁, hu₂⟩ := mem_filter.mp hu
    obtain ⟨hv₁, hv₂⟩ := mem_filter.mp hv
    exact (rank_inj d (hL u hu₁).le (hL v hv₁).le).mp
      (le_antisymm (strip_same hN hu₂ hv₂) (strip_same hN hv₂ hu₂))
  have he : L.filter (fun l => shell n N l p) = (L.filter (fun l => strip N (x n l) p.1)) ∪
      (L.filter (fun l => strip N (y n l) p.2)) := by ext; simp [shell, and_or_left]
  rw [he]
  exact (card_union_le _ _).trans (Nat.add_le_add (h false p.1) (h true p.2))

theorem center (hl : Large n R N) (s : Finset (A n)) (c : ℤ × ℤ) (hs : s ⊆ B n R)
    (hc : ∀ a ∈ s, 0 ≤ (c + Φ N a).1 ∧ 0 ≤ (c + Φ N a).2) :
    ∃ α β : A n → A n,
      (∀ a ∈ s, Positive (x n) (α a)) ∧ (∀ a ∈ s, Positive (y n) (β a)) ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ v, α a v + β a v = α b v + β b v) ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ v, α a v = α b v → a v = b v) ∧
      ∀ l, s.filter (fun a => rect n N l (c + Φ N a)) = s.filter (Q (x n) (y n) α β l) ∨
        ∀ a ∈ s, rect n N l (c + Φ N a) → shell n N l (c + Φ N a) := by
  rcases s.eq_empty_or_nonempty with he | hn
  · subst s
    exact ⟨id, id, by simp⟩
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image s (fun a => (c + Φ N a).1) hn
  obtain ⟨b₀, hb₀, hmin'⟩ := exists_min_image s (fun a => (c + Φ N a).2) hn
  let α (a : A n) := a-a₀
  let β (a : A n) := b₀-a
  have hx (a : A n) : digit (x n) N (α a) = (c + Φ N a).1 - (c + Φ N a₀).1 := by
    simp [α, Φ, digit_sub]
  have hy (a : A n) : digit (y n) N (β a) = (c + Φ N a).2 - (c + Φ N b₀).2 := by
    simp [β, Φ, digit_sub]
    ring
  have hα (a : A n) (ha : a ∈ s) := sub_B (hs ha) (hs ha₀)
  have hβ (a : A n) (ha : a ∈ s) := sub_B (hs hb₀) (hs ha)
  have h₁ (a : A n) (ha : a ∈ s) : 0 ≤ digit (x n) N (α a) := by
    rw [hx]; exact sub_nonneg.mpr (hmin _ ha)
  have h₂ (a : A n) (ha : a ∈ s) : 0 ≤ digit (y n) N (β a) := by
    rw [hy]; exact sub_nonneg.mpr (hmin' _ ha)
  refine ⟨α, β, fun a ha => positive hl false _ (hα a ha) (h₁ a ha),
    fun a ha => positive hl true _ (hβ a ha) (h₂ a ha), ?_, ?_, ?_⟩
  · intros; simp only [α, β, Pi.sub_apply]; ring
  · intro a ha b hb v; simp [α]
  intro l
  have hsub (a : A n) (ha : a ∈ s) (h : rect n N l (c + Φ N a)) :
      Q (x n) (y n) α β l a := by
    constructor
    · refine small hl false _ (hα a ha) _ (h₁ a ha) ?_
      change 8 * digit (x n) N (α a) < (N:ℤ)^x n l
      rw [hx]
      have := (hc a₀ ha₀).1
      have := h.1
      omega
    · refine small hl true _ (hβ a ha) _ (h₂ a ha) ?_
      change 8 * digit (y n) N (β a) < (N:ℤ)^y n l
      rw [hy]
      have := (hc b₀ hb₀).2
      have := h.2
      omega
  by_cases hall : ∀ b ∈ s, Q (x n) (y n) α β l b → rect n N l (c + Φ N b)
  · left
    ext a
    simp only [mem_filter]
    exact and_congr_right (fun ha => ⟨hsub a ha, hall a ha⟩)
  right
  push_neg at hall
  obtain ⟨b, hb, hq, hnrect⟩ := hall
  intro a ha h
  have htx := tail hl (x n) (α b) (hα b hb) (x n l) hq.1
  have hty := tail hl (y n) (β b) (hβ b hb) (y n l) hq.2
  rw [abs_of_nonneg (h₁ b hb), hx] at htx
  rw [abs_of_nonneg (h₂ b hb), hy] at hty
  have := hmin a ha
  have := hmin' a ha
  by_cases hlt : 8 * (c + Φ N b).1 < (N:ℤ)^x n l
  · have hge : ¬8 * (c + Φ N b).2 < (N:ℤ)^y n l := fun e => hnrect ⟨hlt, e⟩
    exact Or.inr ⟨h.2, by omega⟩
  · exact Or.inl ⟨h.1, by omega⟩
end Quilt.Transfer
end

/-! ## LocalSquare -/

/-! Localizing a square estimate and absorbing the two boundary strips. -/
noncomputable section
namespace Quilt.Transfer
open Finset Ordered
open scoped Classical ComplexConjugate

variable {X : Type*} [Fintype X] {n N R r D : ℕ}
variable {μ : ℝ} {χ : A n → X → ℂ} {W : Path → X → ℝ}
variable {L : Finset Path} {S : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
variable {supp : Path → Finset (A n)} {w : Path → A n → ℂ}

/-- The ordered estimate, only on the box needed by the transfer. -/
def OrderedBound (μ : ℝ) (W : Path → X → ℝ) (χ : A n → X → ℂ)
    (L : Finset Path) (R : ℕ) : Prop :=
  ∀ s ⊆ B n R, ∀ α β : A n → A n,
    (∀ a ∈ s, Positive (x n) (α a)) → (∀ a ∈ s, Positive (y n) (β a)) →
    (∀ a ∈ s, ∀ b ∈ s, ∀ v, α a v + β a v = α b v + β b v) →
    (∀ a ∈ s, ∀ b ∈ s, ∀ v, α a v = α b v → a v = b v) →
    ∀ F : A n → ℂ,
    ∑ l ∈ L, energy μ W χ l (s.filter (Q (x n) (y n) α β l)) F ≤
      128 * ∑ a ∈ s, ‖F a‖^2

def Ortho (μ : ℝ) (χ : A n → X → ℂ) (R : ℕ) : Prop :=
  ∀ a ∈ B n R, ∀ b ∈ B n R,
    (μ:ℂ) * ∑ z, χ a z * conj (χ b z) = if a=b then 1 else 0

def conv (N : ℕ) (supp : Path → Finset (A n)) (w : Path → A n → ℂ)
    (f : ℤ × ℤ → ℂ) (l : Path) (p : ℤ × ℤ) :=
  ∑ d ∈ supp l, w l d * (if rect n N l (p - Φ N d) then f (p - Φ N d) else 0)

def block (n R N : ℕ) (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ) :=
  (B n R).filter (fun a => c + Φ N a ∈ S)

theorem reindex (hsup : ∀ l ∈ L, supp l ⊆ B n D) (hw : ∀ l ∈ L, ∀ a ∉ supp l, w l a = 0)
    (hm : ∀ l ∈ L, ∀ a ∈ B n (r+D), ∀ b ∈ B n (r+D), moment μ W χ l a b = w l (b-a))
    (hf : ∀ p ∉ S, f p = 0) (c : ℤ × ℤ) (l : Path) (hl : l ∈ L)
    (a : A n) (ha : a ∈ B n r) :
    conv N supp w f l (c + Φ N a) =
      coeff μ χ (fun z => W l z * synth χ
        ((block n (r+D) N S c).filter (fun b => rect n N l (c + Φ N b)))
        (fun b => f (c + Φ N b)) z) a := by
  let t := (block n (r+D) N S c).filter (fun b => rect n N l (c + Φ N b))
  let F (b : A n) := if rect n N l (c + Φ N b) then f (c + Φ N b) else 0
  have ht : t ⊆ B n (r+D) :=
    fun _ hb => (mem_filter.mp (mem_filter.mp hb).1).1
  have hu : (supp l).image (fun d => a - d) ⊆ B n (r+D) := by
    intro b hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    exact sub_B ha (hsup l hl hd)
  calc
    _ = ∑ b ∈ (supp l).image (fun d => a - d), w l (a-b) * F b := by
      unfold conv
      rw [sum_image (by intro i _ j _ he; exact sub_right_inj.mp he)]
      refine sum_congr rfl fun d _ => ?_
      dsimp [F]
      simp only [sub_sub_cancel, Φ_sub, ← add_sub_assoc]
    _ = ∑ b ∈ B n (r+D), w l (a-b) * F b := by
      refine sum_subset hu ?_
      intro b _ hb
      rw [hw l hl (a-b) (fun hd => hb (mem_image.mpr ⟨a-b, hd, sub_sub_cancel _ _⟩)), zero_mul]
    _ = ∑ b ∈ t, w l (a-b) * F b := by
      refine (sum_subset ht ?_).symm
      intro b hb hbt
      by_cases h : rect n N l (c + Φ N b)
      · have ho : c + Φ N b ∉ S :=
          fun e => hbt (mem_filter.mpr ⟨mem_filter.mpr ⟨hb, e⟩, h⟩)
        simp [F, h, hf _ ho]
      simp [F, h]
    _ = _ := by
      rw [weighted_coeff]
      refine sum_congr rfl fun b hb => ?_
      have he := hm l hl b (ht hb) a (B_mono (Nat.le_add_right r D) ha)
      rw [← he]
      simp only [moment, mul_assoc, F, if_pos (mem_filter.mp hb).2]

theorem local_square (hμ : 0 ≤ μ) (ho : Ortho μ χ (r+D))
    (hW : ∀ l ∈ L, ∀ z, 0 ≤ W l z ∧ W l z ≤ 1)
    (hsup : ∀ l ∈ L, supp l ⊆ B n D) (hw : ∀ l ∈ L, ∀ a ∉ supp l, w l a = 0)
    (hm : ∀ l ∈ L, ∀ a ∈ B n (r+D), ∀ b ∈ B n (r+D), moment μ W χ l a b = w l (b-a))
    (hf : ∀ p ∉ S, f p = 0) (c : ℤ × ℤ) (l : Path) (hl : l ∈ L) :
    ∑ a ∈ B n r, ‖conv N supp w f l (c + Φ N a)‖^2 ≤
      energy μ W χ l ((block n (r+D) N S c).filter (fun b => rect n N l (c + Φ N b)))
        (fun b => f (c + Φ N b)) := by
  let t := (block n (r+D) N S c).filter (fun b => rect n N l (c + Φ N b))
  let F (b : A n) := f (c + Φ N b)
  let g (z : X) := (W l z : ℂ) * synth χ t F z
  have hsub : B n r ⊆ B n (r+D) := B_mono (Nat.le_add_right r D)
  refine le_trans (le_of_eq (sum_congr rfl (fun a ha =>
    congrArg (fun z : ℂ => ‖z‖^2) (reindex (N:=N) hsup hw hm hf c l hl a ha)))) ?_
  refine le_trans (bessel μ χ _ g hμ (fun a ha b hb => ho _ (hsub ha) _ (hsub hb))) ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum (fun z _ => ?_)) hμ
  dsimp only [g]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW l hl z).1]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(hW l hl z).1, (hW l hl z).2]) (sq_nonneg _)

theorem local_all (hl : Large n (r+D) N) (hL : ∀ l ∈ L, l.length = n)
    (hμ : 0 ≤ μ) (ho : Ortho μ χ (r+D))
    (hW : ∀ l ∈ L, ∀ z, 0 ≤ W l z ∧ W l z ≤ 1)
    (hsup : ∀ l ∈ L, supp l ⊆ B n D) (hw : ∀ l ∈ L, ∀ a ∉ supp l, w l a = 0)
    (hm : ∀ l ∈ L, ∀ a ∈ B n (r+D), ∀ b ∈ B n (r+D), moment μ W χ l a b = w l (b-a))
    (hord : OrderedBound μ W χ L (r+D))
    (hS : ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2) (hf : ∀ p ∉ S, f p = 0) (c : ℤ × ℤ) :
    ∑ l ∈ L, ∑ a ∈ B n r, ‖conv N supp w f l (c + Φ N a)‖^2 ≤
      130 * ∑ a ∈ B n (r+D), ‖f (c + Φ N a)‖^2 := by
  let s := block n (r+D) N S c
  let F (a : A n) := f (c + Φ N a)
  have hs : s ⊆ B n (r+D) := filter_subset _ _
  obtain ⟨α, β, hα, hβ, hγ, he, hc⟩ :=
    center hl s c hs (fun a ha => hS _ (mem_filter.mp ha).2)
  let q (l : Path) := s.filter (Q (x n) (y n) α β l)
  let t (l : Path) := s.filter (fun a => rect n N l (c + Φ N a))
  let u (l : Path) := s.filter (fun a => shell n N l (c + Φ N a))
  have hcut (l : Path) (h : l ∈ L) :
      energy μ W χ l (t l) F ≤ energy μ W χ l (q l) F + ∑ a ∈ u l, ‖F a‖^2 := by
    rcases hc l with hgood | hbad
    · change t l = q l at hgood
      rw [hgood]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    have htu : t l ⊆ u l := by
      intro a ha
      obtain ⟨ha',hr⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha', hbad a ha' hr⟩
    have ht : t l ⊆ B n (r+D) := (filter_subset _ s).trans hs
    have hepos : 0 ≤ energy μ W χ l (q l) F :=
      mul_nonneg hμ (sum_nonneg fun z _ => mul_nonneg (hW l h z).1 (sq_nonneg _))
    apply le_add_of_nonneg_of_le hepos
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg htu fun _ _ _ => sq_nonneg _)
    rw [← parseval μ χ (t l) F (fun a ha b hb => ho _ (ht ha) _ (ht hb))]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
      mul_le_of_le_one_left (sq_nonneg _) (hW l h z).2) hμ
  have hboundary : (∑ l ∈ L, ∑ a ∈ u l, ‖F a‖^2) ≤ 2 * ∑ a ∈ s, ‖F a‖^2 := by
    simp only [u, sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast shell_card L hL hl.1 (c + Φ N a)) (sq_nonneg _)
  have htotal : (∑ a ∈ s, ‖F a‖^2) ≤ ∑ a ∈ B n (r+D), ‖F a‖^2 :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ∑ l ∈ L, energy μ W χ l (t l) F :=
      sum_le_sum fun l h => local_square hμ ho hW hsup hw hm hf c l h
    _ ≤ ∑ l ∈ L, (energy μ W χ l (q l) F + ∑ a ∈ u l, ‖F a‖^2) := sum_le_sum hcut
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine le_trans (add_le_add (hord s hs α β hα hβ hγ he F) hboundary) ?_
      rw [← add_mul, show (128:ℝ) + 2 = 130 by norm_num]
      exact mul_le_mul_of_nonneg_left htotal (by norm_num)
end Quilt.Transfer
end

/-! ## Transfer -/

/-! Averaging over all relevant translates. -/
noncomputable section
namespace Quilt.Transfer
open Finset Ordered
open scoped Classical ComplexConjugate

variable {X : Type*} [Fintype X] {n N R r D : ℕ}
variable {μ : ℝ} {χ : A n → X → ℂ} {W : Path → X → ℝ}
variable {L : Finset Path}
variable {supp : Path → Finset (A n)} {w : Path → A n → ℂ}

private theorem pow_bound (k a b : ℕ) (h : 2*k*b ≤ a) :
    (a+b)^k * a ≤ (a + 2*k*b) * a^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 2*k*b ≤ a := by rw [Nat.mul_succ, add_mul] at h; omega
    calc
      _ = ((a+b)^k * a) * (a+b) := by ring
      _ ≤ ((a + 2*k*b) * a^k) * (a+b) := Nat.mul_le_mul_right _ (ih hk)
      _ = ((a + 2*k*b) * (a+b)) * a^k := by ring
      _ ≤ ((a + 2*(k+1)*b) * a) * a^k := by
        apply Nat.mul_le_mul_right
        nlinarith [Nat.mul_le_mul_right b hk]
      _ = _ := by ring

theorem B_card (n r : ℕ) : #(B n r) = (2*r+1)^Fintype.card (Vertex n) := by
  unfold B
  rw [Fintype.card_piFinset]
  simp [Int.card_Icc, show ((r:ℤ)+1 + (r:ℤ)).toNat = 2*r+1 by omega]

/-- At this radius the enlarged box has at most twice as many frequencies. -/
def radius (n D : ℕ) := 2 * Fintype.card (Vertex n) * D

theorem B_ratio (n D r : ℕ) (hr : radius n D ≤ r) :
    #(B n (r+D)) ≤ 2 * #(B n r) := by
  unfold radius at hr
  rw [B_card, B_card, show 2*(r+D)+1 = (2*r+1)+2*D by ring]
  have h : 2*Fintype.card (Vertex n)*(2*D) ≤ 2*r+1 := by nlinarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*r+1 by omega)
  refine (pow_bound _ _ _ h).trans ?_
  rw [mul_right_comm 2 ((2*r+1)^Fintype.card (Vertex n))]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem repeated (T C : Finset (ℤ × ℤ)) (U : Finset (A n))
    (hC : ∀ p ∈ T, ∀ a ∈ U, p - Φ N a ∈ C)
    (g : ℤ × ℤ → ℝ) (hg : ∀ p, 0 ≤ g p) :
    (U.card : ℝ) * (∑ p ∈ T, g p) ≤ ∑ c ∈ C, ∑ a ∈ U, g (c + Φ N a) := by
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha => ?_
  have hsub : T.image (fun p => p - Φ N a) ⊆ C := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    exact hC p hp a ha
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg _)
  rw [sum_image (by intro i _ j _ he; exact sub_left_inj.mp he)]
  simp

private theorem shifted (S C : Finset (ℤ × ℤ)) (U : Finset (A n))
    (g : ℤ × ℤ → ℝ) (hg : ∀ p, 0 ≤ g p) (hz : ∀ p ∉ S, g p = 0) :
    (∑ c ∈ C, ∑ a ∈ U, g (c + Φ N a)) ≤ (U.card : ℝ) * (∑ p ∈ S, g p) := by
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  let T := C.image (fun p => p + Φ N a)
  have he : ∑ p ∈ S, g p = ∑ p ∈ T ∪ S, g p :=
    sum_subset subset_union_right (fun p _ hp => hz p hp)
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show T ⊆ T ∪ S from subset_union_left) (fun _ _ _ => hg _))
  unfold T
  rw [sum_image (by intro i _ j _ he'; exact add_right_cancel he')]

theorem transfer (hl : Large n (r+D) N) (hr : radius n D ≤ r) (hL : ∀ l ∈ L, l.length = n)
    (hμ : 0 ≤ μ) (ho : Ortho μ χ (r+D))
    (hW : ∀ l ∈ L, ∀ z, 0 ≤ W l z ∧ W l z ≤ 1)
    (hsup : ∀ l ∈ L, supp l ⊆ B n D) (hw : ∀ l ∈ L, ∀ a ∉ supp l, w l a = 0)
    (hm : ∀ l ∈ L, ∀ a ∈ B n (r+D), ∀ b ∈ B n (r+D), moment μ W χ l a b = w l (b-a))
    (hord : OrderedBound μ W χ L (r+D))
    (S T : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℂ) (hS : ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hf : ∀ p ∉ S, f p = 0) :
    ∑ l ∈ L, ∑ p ∈ T, ‖conv N supp w f l p‖^2 ≤ 260 * ∑ p ∈ S, ‖f p‖^2 := by
  let C := (T ×ˢ B n r).image (fun z => z.1 - Φ N z.2)
  have hc : ∀ p ∈ T, ∀ a ∈ B n r, p - Φ N a ∈ C :=
    fun p hp a ha => mem_image.mpr ⟨(p,a), mem_product.mpr ⟨hp,ha⟩, rfl⟩
  have hp : (0:ℝ) < #(B n r) := by rw [B_card]; positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ ∑ l ∈ L, ∑ c ∈ C, ∑ a ∈ B n r, ‖conv N supp w f l (c + Φ N a)‖^2 := by
      rw [mul_sum]
      exact sum_le_sum fun l _ =>
        repeated T C _ hc (fun p => ‖conv N supp w f l p‖^2) fun _ => sq_nonneg _
    _ ≤ ∑ c ∈ C, 130 * ∑ a ∈ B n (r+D), ‖f (c + Φ N a)‖^2 := by
      rw [sum_comm]
      exact sum_le_sum fun c _ => local_all hl hL hμ ho hW hsup hw hm hord hS hf c
    _ ≤ 130 * ((#(B n (r+D)) : ℝ) * (∑ p ∈ S, ‖f p‖^2)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (shifted S C _ (fun p => ‖f p‖^2)
        (fun _ => sq_nonneg _) (fun p h => by simp [hf p h])) (by norm_num)
    _ ≤ 130 * (2 * (#(B n r) : ℝ) * (∑ p ∈ S, ‖f p‖^2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast B_ratio n D r hr) (sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)
    _ = _ := by ring

theorem spectrum (hl : Large n R N) {l : Path} (h : l.length ≤ n)
    (a : A n) (ha : a ∈ B n R) (hs : ∀ v, ¬ (v.val <+: l ∧ v.val ≠ l) → a v = 0) :
    16 * |(Φ N a).1| < (N:ℤ)^x n l ∧ 16 * |(Φ N a).2| < (N:ℤ)^y n l := by
  have ha' := B_mono (Nat.le_add_right R R) ha
  have hh (v : Vertex n) := (lt_both v.2 h).mpr
  simp only [Φ, abs_neg]
  exact ⟨tail hl (x n) a ha' _ (fun v hv => hs v (fun e => (not_lt.mpr hv) (hh v e).1)),
    tail hl (y n) a ha' _ (fun v hv => hs v (fun e => (not_lt.mpr hv) (hh v e).2))⟩

theorem eventually_large (n R : ℕ) : ∀ᶠ N in Filter.atTop, Large n R N := by
  filter_upwards [Filter.eventually_ge_atTop (2 + 16 * Fintype.card (Vertex n) * (2*R))]
    with N hN
  exact ⟨by omega, by omega⟩
end Quilt.Transfer
end

/-! ## Stack -/

/-! A finite square function bound by the Schur test on the matrix of intersections. -/
noncomputable section
namespace Quilt.Ordered.Stack
open Finset
open scoped ComplexConjugate Classical

variable {I U X : Type*}

def mass (s : Finset I) (f : I → ℂ) : ℝ := ∑ i ∈ s, ‖f i‖ ^ 2
def dot (s : Finset I) (f g : I → ℂ) : ℂ := ∑ i ∈ s, f i * conj (g i)
def act (K : I → X → ℂ) (s : Finset I) (f : I → ℂ) (x : X) : ℂ :=
  ∑ i ∈ s, f i * K i x
def adj (K : I → X → ℂ) (t : Finset X) (g : X → ℂ) (i : I) : ℂ :=
  ∑ x ∈ t, g x * conj (K i x)

theorem mass_nn (s : Finset I) (f : I → ℂ) : 0 ≤ mass s f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem self (s : Finset I) (f : I → ℂ) : dot s f f = ↑(mass s f) := by
  simp [dot, mass, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem norm_self (s : Finset I) (f : I → ℂ) : ‖dot s f f‖ = mass s f := by
  rw [self, Complex.norm_real, Real.norm_of_nonneg (mass_nn _ _)]

theorem cs (s : Finset I) (f g : I → ℂ) :
    ‖dot s f g‖ ^ 2 ≤ mass s f * mass s g := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simpa only [norm_mul, RCLike.norm_conj, mass] using
    sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun i => ‖g i‖)

theorem transpose (K : I → X → ℂ) (s : Finset I) (t : Finset X) (f : I → ℂ)
    (g : X → ℂ) : dot t (act K s f) g = dot s f (adj K t g) := by
  simp only [dot, act, adj, sum_mul, map_sum, map_mul, starRingEnd_self_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem cancel_sq {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b * a) : a ≤ b := by
  by_cases h' : a ≤ 0
  · exact h'.trans hb
  · rw [sq] at h
    exact le_of_mul_le_mul_right h (lt_of_not_ge h')

theorem dual (K : I → X → ℂ) (s : Finset I) (t : Finset X) (c : ℝ)
    (hK : ∀ f, mass t (act K s f) ≤ c^2 * mass s f)
    (g : X → ℂ) : mass s (adj K t g) ≤ c^2 * mass t g := by
  apply cancel_sq (mul_nonneg (sq_nonneg _) (mass_nn _ _))
  calc
    _ = ‖dot t (act K s (adj K t g)) g‖ ^ 2 := by rw [transpose, norm_self]
    _ ≤ _ := cs _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hK _) (mass_nn _ _)).trans_eq (by ring)

def extAdj (K : U → I → X → ℂ) (q : U → Finset I) (t : Finset X)
    (g : U → X → ℂ) (u : U) (i : I) : ℂ :=
  if i ∈ q u then adj (K u) t (g u) i else 0

theorem pair_dot (K : U → I → X → ℂ) (q : U → Finset I) (s : Finset I)
    (t : Finset X) (g : U → X → ℂ) (u v : U) (hu : q u ⊆ s) :
    dot s (extAdj K q t g u) (extAdj K q t g v) =
    dot (q u ∩ q v) (adj (K u) t (g u)) (adj (K v) t (g v)) := by
  unfold dot
  rw [← sum_subset ((inter_subset_left : q u ∩ q v ⊆ q u).trans hu)
      (f := fun i => extAdj K q t g u i * conj (extAdj K q t g v i)) (by
        intro i _ hi
        by_cases h : i ∈ q u
        · simp [extAdj, (show i ∉ q v from fun h' => hi (mem_inter.mpr ⟨h,h'⟩))]
        · simp [extAdj, h])]
  apply sum_congr rfl
  intro i hi
  simp [extAdj,(mem_inter.mp hi).1,(mem_inter.mp hi).2]

theorem pair_est (K : U → I → X → ℂ) (q : U → Finset I) (s : Finset I)
    (t : Finset X) (g : U → X → ℂ) (u v : U) (hu : q u ⊆ s)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK : ∀ f, mass t (act (K u) (q u ∩ q v) f) ≤ a^2 * mass (q u ∩ q v) f)
    (hL : ∀ f, mass t (act (K v) (q v ∩ q u) f) ≤ b^2 * mass (q v ∩ q u) f) :
    ‖dot s (extAdj K q t g u) (extAdj K q t g v)‖ ≤
      a*b * ((mass t (g u)+mass t (g v))/2) := by
  rw [pair_dot K q s t g u v hu]
  rw [inter_comm (q v)] at hL
  have h := (cs (q u ∩ q v) (adj (K u) t (g u)) (adj (K v) t (g v))).trans
    (mul_le_mul (dual _ _ _ a hK (g u)) (dual _ _ _ b hL (g v)) (mass_nn _ _)
      (mul_nonneg (sq_nonneg _) (mass_nn _ _)))
  have hx := mass_nn t (g u)
  have hy := mass_nn t (g v)
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ?_
  have hxy : mass t (g u) * mass t (g v) ≤ ((mass t (g u) + mass t (g v))/2)^2 := by
    nlinarith only [sq_nonneg (mass t (g u)-mass t (g v))]
  rw [mul_pow, mul_pow]
  exact (by ring : _ = a^2 * b^2 * (mass t (g u)*mass t (g v))).trans_le
    (mul_le_mul_of_nonneg_left hxy (by positivity))

theorem schur (r : Finset U) (a : U → U → ℝ) (C : ℝ) (w : U → ℝ)
    (hw : ∀ u, 0 ≤ w u)
    (hr : ∀ u ∈ r, ∑ v ∈ r, a u v * a v u ≤ C) :
    ∑ u ∈ r, ∑ v ∈ r, a u v * a v u * ((w u+w v)/2) ≤ C * ∑ u ∈ r, w u := by
  have row : ∑ u ∈ r, ∑ v ∈ r, a u v * a v u * w u ≤ C * ∑ u ∈ r, w u := by
    rw [mul_sum]
    exact sum_le_sum fun u hu => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hr _ hu) (hw _)
  have col : ∑ u ∈ r, ∑ v ∈ r, a u v * a v u * w v ≤ C * ∑ u ∈ r, w u := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      by rw [mul_comm (a _ _)])) row
  simp_rw [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  linarith

theorem stacked (K : U → I → X → ℂ) (q : U → Finset I) (s : Finset I)
    (t : Finset X) (r : Finset U) (a : U → U → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (ha : ∀ u v, 0 ≤ a u v) (hq : ∀ u ∈ r, q u ⊆ s)
    (hK : ∀ u ∈ r, ∀ v ∈ r, ∀ f,
      mass t (act (K u) (q u ∩ q v) f) ≤ (a u v)^2 * mass (q u ∩ q v) f)
    (hr : ∀ u ∈ r, ∑ v ∈ r, a u v * a v u ≤ C) (f : I → ℂ) :
    ∑ u ∈ r, mass t (act (K u) (q u) f) ≤ C * mass s f := by
  let g (u : U) := act (K u) (q u) f
  let B := extAdj K q t g
  let G (i : I) := ∑ u ∈ r, B u i
  have hGG : dot s G G = ∑ u ∈ r, ∑ v ∈ r, dot s (B u) (B v) := by
    simp only [dot, G, map_sum, sum_mul, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hG : mass s G ≤ C * ∑ u ∈ r, mass t (g u) := by
    rw [← norm_self, hGG]
    refine (norm_sum_le _ _).trans (le_trans ?_
      (schur r a C (fun u => mass t (g u)) (fun _ => mass_nn _ _) hr))
    refine sum_le_sum fun u hu => (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
    exact pair_est K q s t g u v (hq u hu) _ _ (ha u v) (ha v u) (hK u hu v hv) (hK v hv u hu)
  have hfG : dot s f G = ↑(∑ u ∈ r, mass t (g u)) := by
    simp only [dot, G, map_sum, mul_sum, Complex.ofReal_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    rw [← self, show g u = act (K u) (q u) f from rfl, transpose]
    unfold dot
    symm
    rw [← sum_subset (hq u hu) (f := fun i => f i * conj (B u i)) (by
      intro i _ hi
      simp [B,extAdj,hi])]
    exact sum_congr rfl fun i hi => by simp [B,extAdj,hi,g]
  apply cancel_sq (mul_nonneg hC (mass_nn _ _))
  have hg : 0 ≤ ∑ u ∈ r, mass t (g u) := sum_nonneg fun _ _ => mass_nn _ _
  calc
    _ = ‖dot s f G‖^2 := by rw [hfG, Complex.norm_real, Real.norm_of_nonneg hg]
    _ ≤ _ := cs _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hG (mass_nn s f)).trans_eq (by dsimp [g]; ring)

variable [Fintype X]

def kernel (μ : ℝ) (W : Path → X → ℝ) (χ : I → X → ℂ) (u : Path) (i : I)
    (z : X) : ℂ := χ i z * Real.sqrt (μ * W u z)

theorem act_energy (μ : ℝ) (W : Path → X → ℝ) (χ : I → X → ℂ) (u : Path)
    (s : Finset I) (f : I → ℂ) (hμ : 0 ≤ μ) (hW : ∀ z, 0 ≤ W u z) :
    mass univ (act (kernel μ W χ u) s f) = energy μ W χ u s f := by
  simp only [mass, act, kernel, energy, ← mul_assoc, ← sum_mul, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_sum]
  exact sum_congr rfl fun z _ => by rw [Real.sq_sqrt (mul_nonneg hμ (hW z))]; ring

end Quilt.Ordered.Stack

namespace Quilt.Ordered
open Finset
open scoped ComplexConjugate Classical
variable {n : ℕ} {I X : Type*} [Fintype X]

theorem expand_energy (μ : ℝ) (W : Path → X → ℝ) (χ : I → X → ℂ) (u : Path)
    (s : Finset I) (f : I → ℂ) :
    (energy μ W χ u s f : ℂ) = ∑ a ∈ s, ∑ b ∈ s,
      (f a * conj (f b)) * moment μ W χ u a b := by
  simp only [energy, moment, Complex.ofReal_mul, Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul, mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem orthogonal [DecidableEq I] (μ : ℝ) (χ : I → X → ℂ) (s : Finset I)
    (horth : ∀ a ∈ s, ∀ b ∈ s, (μ : ℂ) * ∑ z : X, χ a z * conj (χ b z) =
      if a = b then 1 else 0)
    (t : Finset I) (ht : t ⊆ s) (f : I → ℂ) :
    μ * ∑ z : X, ‖∑ a ∈ t, f a * χ a z‖ ^ 2 = ∑ a ∈ t, ‖f a‖^2 := by
  have h := expand_energy μ (fun _ _ => 1) χ [] t f
  simp only [energy, moment, Complex.ofReal_one, one_mul] at h
  apply Complex.ofReal_injective
  rw [h, Complex.ofReal_sum]
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single_of_mem a ha]
  · rw [horth _ (ht ha) _ (ht ha)]
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  intro b hb hba
  simp [horth _ (ht ha) _ (ht hb), Ne.symm hba]

theorem compress_energy (μ : ℝ) (W : Path → X → ℝ) (χ : I → X → ℂ)
    (s : Finset I) (α : I → Vertex n → ℤ) (hc : Compression μ W χ s α)
    (u v : Path) (hv : v.length ≤ n) (huv : u <+: v)
    (t : Finset I) (ht : t ⊆ s)
    (h : ∀ a ∈ t, ∀ b ∈ t, ∀ w : Vertex n, u <+: w.val → w.val <+: v → w.val ≠ v →
        α a w = α b w) (f : I → ℂ) :
    energy μ W χ v t f = (1/2 : ℝ) ^ (v.length - u.length) * energy μ W χ u t f := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,expand_energy,expand_energy,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [hc u v hv huv a (ht ha) b (ht hb) (h a ha b hb)]
  ring

end Quilt.Ordered
end

/-! ## Root -/

/-! Reduction to maximal subtrees on which the common digit sum vanishes. -/

noncomputable section
namespace Quilt.Ordered
open Finset
open scoped Classical

variable {n : ℕ} {I X : Type*}

structure Labels (n : ℕ) (I : Type*) where
  s : Finset I
  α : I → Vertex n → ℤ
  β : I → Vertex n → ℤ
  hα : ∀ a ∈ s, Positive (x n) (α a)
  hβ : ∀ a ∈ s, Positive (y n) (β a)
  hγ : ∀ a ∈ s, ∀ b ∈ s, ∀ v, α a v + β a v = α b v + β b v

namespace Labels
variable (A : Labels n I)

def q (u : Path) := A.s.filter (Q (x n) (y n) A.α A.β u)

def Flat (u : Path) : Prop :=
  ∀ a ∈ A.s, ∀ w : Vertex n, u <+: w.val → A.α a w + A.β a w = 0

def Root (u : Path) : Prop :=
  u.length ≤ n ∧ A.Flat u ∧ ∀ v, v <+: u → A.Flat v → v = u

theorem sub (u : Path) : A.q u ⊆ A.s := filter_subset _ _

theorem root_exists (l : Path) (hl : l.length = n) (hq : (A.q l).Nonempty) :
    ∃ u, u <+: l ∧ A.Root u := by
  have h : A.Flat l := by
    obtain ⟨b,hb⟩ := hq
    obtain ⟨hb,hx,hy⟩ := mem_filter.mp hb
    intro a ha w hw
    have e := hw.eq_of_length (le_antisymm hw.length_le (w.2.trans_eq hl.symm))
    rw [A.hγ a ha b hb, hx w (by rw [e]), hy w (by rw [e]), zero_add]
  let r := ((range (n+1)).image (fun j => l.take j)).filter A.Flat
  have mem (u : Path) (hu : u <+: l) (h' : A.Flat u) : u ∈ r :=
    mem_filter.mpr ⟨mem_image.mpr ⟨u.length, mem_range.mpr (by have := hu.length_le; omega),
      (List.prefix_iff_eq_take.mp hu).symm⟩, h'⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image r List.length ⟨l,mem l List.prefix_rfl h⟩
  obtain ⟨hu,hf⟩ := mem_filter.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  have hp := List.take_prefix j l
  exact ⟨_, hp, hp.length_le.trans_eq hl, hf, fun v hv hv' =>
    hv.eq_of_length (le_antisymm hv.length_le (hmin _ (mem _ (hv.trans hp) hv')))⟩

/-- On a flat subtree both projections agree. A last nonzero pair on its branch
would have two nonnegative entries of sum zero. -/
theorem flat_q (u l : Path) (hl : l.length ≤ n) (hp : u <+: l) (hf : A.Flat u) :
    A.q l = A.q u := by
  have hu := hp.length_le.trans hl
  obtain ⟨hx,hy⟩ := (le_both hu hl).mpr hp
  ext a
  simp only [q, mem_filter, Q]
  refine ⟨?_, fun h => ⟨h.1,fun v hv => h.2.1 v (hx.trans hv),fun v hv =>
    h.2.2 v (hy.trans hv)⟩⟩
  rintro ⟨ha,hα,hβ⟩
  let r := univ.filter (fun v : Vertex n =>
    (x n u ≤ x n v.val ∧ A.α a v ≠ 0) ∨ (y n u ≤ y n v.val ∧ A.β a v ≠ 0))
  have no : ¬r.Nonempty := by
    intro hr
    have spec (v : Vertex n) (hv : v ∈ r) :
        u <+: v.val ∧ v.val <+: l ∧ A.α a v ≠ 0 := by
      have hv' := (mem_filter.mp hv).2
      have hu' : u <+: v.val := by
        rcases hv' with ⟨h1,h2⟩|⟨h1,h2⟩
        · exact x_interval hu hl v.2 hp h1 (le_of_not_ge (fun h => h2 (hα _ h)))
        · exact y_interval hu hl v.2 hp h1 (le_of_not_ge (fun h => h2 (hβ _ h)))
      have hv0 := hf a ha v hu'
      have h1 : A.α a v ≠ 0 := by omega
      have h2 : A.β a v ≠ 0 := by omega
      exact ⟨hu', (le_both v.2 hl).mp ⟨le_of_not_ge (fun h => h1 (hα _ h)),
        le_of_not_ge (fun h => h2 (hβ _ h))⟩, h1⟩
    obtain ⟨v,hv,hmax⟩ := exists_max_image r (fun v => v.val.length) hr
    obtain ⟨huv,hvl,hne⟩ := spec v hv
    obtain ⟨hux,huy⟩ := (le_both hu v.2).mpr huv
    have hle (w : Vertex n) (hw : w ∈ r) :=
      (le_both w.2 v.2).mpr (List.prefix_of_prefix_length_le (spec w hw).2.1 hvl (hmax _ hw))
    have ea := A.hα _ ha v (fun w h => by
      by_contra he
      exact (not_le_of_gt h) (hle w (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hux.trans h.le,he⟩⟩)).1)
    have eb := A.hβ _ ha v (fun w h => by
      by_contra he
      exact (not_le_of_gt h) (hle w (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨huy.trans h.le,he⟩⟩)).2)
    have := hf a ha v huv
    omega
  exact ⟨ha,fun v hv => by
    by_contra he
    exact no ⟨v,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨hv,he⟩⟩⟩,
    fun v hv => by
      by_contra he
      exact no ⟨v,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨hv,he⟩⟩⟩⟩

theorem count_leaves (n : ℕ) (u : Path) (L : Finset Path)
    (hL : ∀ l ∈ L, l.length = n ∧ u <+: l) :
    L.card ≤ 2 ^ (n-u.length) := by
  let d : {l // l ∈ L} → List.Vector Bool (n-u.length) :=
    fun l => ⟨l.1.drop u.length, by rw [List.length_drop, (hL _ l.2).1]⟩
  have hd : Function.Injective d := by
    intro l m h
    apply Subtype.ext
    have he : l.1.drop u.length = m.1.drop u.length := congrArg Subtype.val h
    have hl := List.prefix_iff_eq_take.mp (hL _ l.2).2
    have hm := List.prefix_iff_eq_take.mp (hL _ m.2).2
    exact (List.take_append_drop u.length l.1).symm.trans
      ((congrArg₂ List.append (hl.symm.trans hm) he).trans (List.take_append_drop u.length m.1))
  simpa [Fintype.card_congr (Equiv.vectorEquivFin Bool (n-u.length)), Fintype.card_fun]
    using Fintype.card_le_of_injective d hd

variable [Fintype X]
theorem reduce (L : Finset Path) (μ : ℝ) (W : Path → X → ℝ) (χ : I → X → ℂ)
    (hL : ∀ l ∈ L, l.length = n)
    (hμ : 0 ≤ μ) (hW : ∀ u : Path, u.length ≤ n → ∀ z, 0 ≤ W u z ∧ W u z ≤ 1)
    (hC : Compression μ W χ A.s A.α) (f : I → ℂ) :
    ∃ r : Finset Path, (∀ u ∈ r, A.Root u) ∧
      ∑ l ∈ L, energy μ W χ l (A.q l) f ≤ ∑ u ∈ r, energy μ W χ u (A.q u) f := by
  let T := L.filter (fun l => (A.q l).Nonempty)
  let root (l : Path) := if h : ∃ u, u <+: l ∧ A.Root u then h.choose else []
  have hr (l : Path) (hl : l ∈ T) : root l <+: l ∧ A.Root (root l) := by
    obtain ⟨hl,hn⟩ := mem_filter.mp hl
    have hex := A.root_exists l (hL _ hl) hn
    simp only [root,dif_pos hex]
    exact hex.choose_spec
  refine ⟨T.image root, ?_, ?_⟩
  · intro u hu
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    exact (hr _ hl).2
  rw [← sum_subset (show T ⊆ L from filter_subset _ _)
      (f := fun l => energy μ W χ l (A.q l) f) (by
        intro l hl hn
        have h : A.q l = ∅ := not_nonempty_iff_eq_empty.mp (fun h => hn (mem_filter.mpr ⟨hl,h⟩))
        simp [energy,h])]
  rw [← sum_fiberwise_of_maps_to (show ∀ l ∈ T, root l ∈ T.image root from
    fun l hl => mem_image_of_mem root hl)]
  apply sum_le_sum
  intro u hu
  have hroot : A.Root u := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    exact (hr _ hl).2
  let B := T.filter (fun l => root l = u)
  have spec (l : Path) (hl : l ∈ B) : l.length = n ∧ u <+: l := by
    obtain ⟨hl,h⟩ := mem_filter.mp hl
    exact ⟨hL l (mem_filter.mp hl).1, h ▸ (hr l hl).1⟩
  have eq (l : Path) (hl : l ∈ B) : energy μ W χ l (A.q l) f =
      (1/2 : ℝ)^(n-u.length) * energy μ W χ u (A.q u) f := by
    obtain ⟨he,hp⟩ := spec l hl
    rw [A.flat_q u l he.le hp hroot.2.1, compress_energy μ W χ A.s A.α hC u l he.le hp
      (A.q u) (A.sub _) _ f, he]
    intro a ha b hb w hw _ _
    have hx := ((le_both hroot.1 w.2).mpr hw).1
    rw [(mem_filter.mp ha).2.1 _ hx,(mem_filter.mp hb).2.1 _ hx]
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, ← mul_assoc]
  have hbound : (B.card : ℝ) * (1/2 : ℝ)^(n-u.length) ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast count_leaves n u B spec
  have he : 0 ≤ energy μ W χ u (A.q u) f :=
    mul_nonneg hμ (sum_nonneg fun z _ => mul_nonneg (hW _ hroot.1 z).1 (sq_nonneg _))
  exact mul_le_of_le_one_left he hbound

end Labels
end Quilt.Ordered
end

/-! ## Distance -/

/-! Distance to the first split, and sparse rows after grouping branches by two distances. -/

noncomputable section
namespace Quilt.Ordered
open Finset
open scoped Classical

variable {n : ℕ} {u v w : Path} {I X : Type*}

private theorem common_exists (u v : Path) :
    ∃ w, w <+: u ∧ w <+: v ∧ ∀ z, z <+: u → z <+: v → z.length ≤ w.length := by
  let R := ((range (u.length+1)).image (fun j => u.take j)).filter (· <+: v)
  have mem (z : Path) (hu : z <+: u) (hv : z <+: v) : z ∈ R :=
    mem_filter.mpr ⟨mem_image.mpr ⟨z.length, mem_range.mpr (Nat.lt_succ_of_le hu.length_le),
      (List.prefix_iff_eq_take.mp hu).symm⟩, hv⟩
  obtain ⟨w,hw,hmax⟩ := exists_max_image R List.length ⟨[],mem [] (by simp) (by simp)⟩
  obtain ⟨hw,hv⟩ := mem_filter.mp hw
  obtain ⟨j,_,rfl⟩ := mem_image.mp hw
  exact ⟨_,List.take_prefix _ _, hv, fun z hu hv => hmax _ (mem _ hu hv)⟩

def common (u v : Path) := (common_exists u v).choose

theorem common_l (u v : Path) : common u v <+: u := (common_exists u v).choose_spec.1
theorem common_r (u v : Path) : common u v <+: v := (common_exists u v).choose_spec.2.1
theorem common_max (hu : w <+: u) (hv : w <+: v) : w.length ≤ (common u v).length :=
  (common_exists u v).choose_spec.2.2 w hu hv
theorem common_symm (u v : Path) : (common u v).length = (common v u).length :=
  le_antisymm (common_max (common_r _ _) (common_l _ _)) (common_max (common_r _ _) (common_l _ _))

def dist (u v : Path) : ℕ := u.length - ((common u v).length + 1)

namespace Labels
variable (A : Labels n I)

theorem split_lt (hu : A.Root u) (hv : A.Root v) (hne : v ≠ u) :
    (common u v).length < u.length := by
  refine lt_of_le_of_ne (common_l u v).length_le ?_
  intro h
  have he := (common_l u v).eq_of_length h
  exact hne (hv.2.2 u (he ▸ common_r u v) hu.2.1).symm

theorem shared (u v : Path) (hv : A.Root v)
    (a : I) (ha : a ∈ A.q u ∩ A.q v) (b : I) (hb : b ∈ A.q u ∩ A.q v)
    (w : Vertex n) (hw : ¬w.val <+: v) : A.α a w = A.α b w := by
  obtain ⟨ha,hxa,hya⟩ := mem_filter.mp (mem_inter.mp ha).2
  obtain ⟨hb,hxb,hyb⟩ := mem_filter.mp (mem_inter.mp hb).2
  by_cases hx : x n v ≤ x n w.val
  · rw [hxa _ hx,hxb _ hx]
  have hy : y n v ≤ y n w.val :=
    le_of_not_ge (fun h => hw ((le_both w.2 hv.1).mp ⟨le_of_not_ge hx,h⟩))
  have h := A.hγ a ha b hb w
  rw [hya _ hy, hyb _ hy] at h
  simpa using h

/-- Two possible roots whose parents are on the same side of u have the
same parent. Otherwise the nearer parent is flat. -/
theorem nearer (d : Bool) (hu : A.Root u) (hv : A.Root v) (hw : A.Root w)
    (hwq : (A.q u ∩ A.q w).Nonempty) (hlen : v.dropLast.length = w.dropLast.length)
    (hv0 : 0 < v.length) (hvp : ¬ v.dropLast <+: u)
    (hside : rank d n v < rank d n u) :
    rank d n v.dropLast ≤ rank d n w.dropLast := by
  by_contra! h
  have hvl := v.dropLast_prefix.length_le.trans hv.1
  have hwl := w.dropLast_prefix.length_le.trans hw.1
  have hvx := ((subtree d hvl hv.1).mp v.dropLast_prefix).1
  have h1 : rank d n w ≤ rank d n v.dropLast := by
    refine le_of_not_ge fun h' => ?_
    have he := (rank_interval d hwl hw.1 hvl w.dropLast_prefix h.le h').eq_of_length hlen.symm
    rw [he] at h
    exact (lt_irrefl _ h)
  have h2 : rank (!d) n u ≤ rank (!d) n v.dropLast := by
    refine le_of_not_ge fun h' => hvp ((le_both hvl hu.1).mp ?_)
    have hx := hvx.trans hside.le
    cases d
    · exact ⟨hx,h'⟩
    · exact ⟨h',hx⟩
  obtain ⟨b,hb⟩ := hwq
  obtain ⟨hb1,hx1,hy1⟩ := mem_filter.mp (mem_inter.mp hb).1
  obtain ⟨_,hx2,hy2⟩ := mem_filter.mp (mem_inter.mp hb).2
  have hf : A.Flat v.dropLast := by
    intro a ha z hz
    rw [A.hγ a ha b hb1]
    have h3 := h1.trans ((subtree d hvl z.2).mp hz).1
    have h4 := h2.trans ((subtree (!d) hvl z.2).mp hz).1
    cases d
    · rw [hx2 z h3,hy1 z h4,zero_add]
    · rw [hx1 z h4,hy2 z h3,zero_add]
  have hlen' := congrArg List.length (hv.2.2 v.dropLast v.dropLast_prefix hf)
  rw [List.length_dropLast] at hlen'
  omega

def code (n : ℕ) (u v : Path) : ℕ × ℕ × Bool × Bool :=
  (dist u v, dist v u, decide (x n v < x n u), v.getLastD false)

def Good (u v : Path) := A.Root v ∧ v ≠ u ∧ (A.q u ∩ A.q v).Nonempty

theorem code_inj (hu : A.Root u) (hv : A.Good u v) (hw : A.Good u w)
    (he : code n u v = code n u w) : v = w := by
  obtain ⟨hv,hvu,hvp⟩ := hv
  obtain ⟨hw,hwu,hwp⟩ := hw
  have h1 := A.split_lt hu hv hvu
  have h2 := A.split_lt hu hw hwu
  have h3 := A.split_lt hv hu hvu.symm
  have h4 := A.split_lt hw hu hwu.symm
  rw [common_symm v u] at h3
  rw [common_symm w u] at h4
  simp only [code,Prod.mk.injEq, dist,common_symm v u,common_symm w u,
    decide_eq_decide] at he
  obtain ⟨hs,ht,hside,hlast⟩ := he
  have hd : (common u v).length = (common u w).length := by omega
  have hlen : v.dropLast.length = w.dropLast.length := by simp only [List.length_dropLast]; omega
  have heq : v.dropLast = w.dropLast := by
    by_cases hz : v.dropLast.length ≤ (common u v).length
    · have hp := List.prefix_of_prefix_length_le v.dropLast_prefix (common_r u v) hz
      have hq := List.prefix_of_prefix_length_le w.dropLast_prefix (common_r u w)
        (hlen.symm.trans_le (hz.trans_eq hd))
      exact (List.prefix_of_prefix_length_le (hp.trans (common_l u v))
        (hq.trans (common_l u w)) hlen.le).eq_of_length hlen
    have hvp' : ¬ v.dropLast <+: u := fun h => hz (common_max h v.dropLast_prefix)
    have hwp' : ¬ w.dropLast <+: u := fun h =>
      hz (hlen.trans_le ((common_max h w.dropLast_prefix).trans_eq hd.symm))
    obtain ⟨d,hv',hw'⟩ : ∃ d : Bool, rank d n v < rank d n u ∧ rank d n w < rank d n u := by
      by_cases h : x n v < x n u
      · exact ⟨false,h,hside.mp h⟩
      have h' : ¬ x n w < x n u := mt hside.mpr h
      exact ⟨true,lt_of_not_ge (fun k => hvu ((hv.2.2 u ((le_both hu.1 hv.1).mp
        ⟨le_of_not_gt h,k⟩) hu.2.1).symm)),
        lt_of_not_ge (fun k => hwu ((hw.2.2 u ((le_both hu.1 hw.1).mp
        ⟨le_of_not_gt h',k⟩) hu.2.1).symm))⟩
    exact (rank_inj d (v.dropLast_prefix.length_le.trans hv.1)
      (w.dropLast_prefix.length_le.trans hw.1)).mp (le_antisymm
      (A.nearer d hu hv hw hwp hlen (by omega) hvp' hv')
      (A.nearer d hu hw hv hvp hlen.symm (by omega) hwp' hw'))
  have hvn : v ≠ [] := by intro h; rw [h] at h3; simp at h3
  have hwn : w ≠ [] := by intro h; rw [h] at h4; simp at h4
  have last (a : Path) (ha : a ≠ []) : a.getLastD false = a.getLast ha := by
    cases a with
    | nil => contradiction
    | cons => rfl
  rw [last v hvn,last w hwn] at hlast
  exact (List.dropLast_append_getLast hvn).symm.trans
    ((congrArg₂ List.append heq (congrArg (fun b => [b]) hlast)).trans
      (List.dropLast_append_getLast hwn))

end Labels
end Quilt.Ordered
end

/-! ## Ordered -/

/-! Ordered square estimate for a finite set of frequencies with a common digit sum. -/
noncomputable section
namespace Quilt.Ordered
open Finset
open scoped Classical

variable {n : ℕ} {u v : Path} {I X : Type*}

namespace Labels

def factor (A : Labels n I) (u v : Path) : ℝ :=
  if (A.q u ∩ A.q v).Nonempty then (3/4 : ℝ)^dist u v else 0

def score (p : ℕ × ℕ × Bool × Bool) : ℝ := (3/4 : ℝ)^p.1 * (3/4 : ℝ)^p.2.1

theorem score_bound (n : ℕ) :
    ∑ p ∈ (range n ×ˢ (range n ×ˢ (univ : Finset (Bool × Bool)))), score p ≤ 64 := by
  have h : ∑ i ∈ range n, (3/4 : ℝ)^i ≤ 4 := by
    linarith only [geom_sum_mul (3/4 : ℝ) n, show 0 ≤ (3/4 : ℝ)^n by positivity]
  have h' : (∑ i ∈ range n, (3/4 : ℝ)^i)^2 ≤ 4^2 :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) h 2
  simp only [sum_product, score, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, ← mul_sum, ← sum_mul]
  linarith

variable (A : Labels n I)
theorem factor_nn (u v : Path) : 0 ≤ A.factor u v := by
  unfold factor
  split <;> positivity

theorem row (r : Finset Path) (hr : ∀ w ∈ r, A.Root w) (hu : u ∈ r) :
    ∑ v ∈ r, A.factor u v * A.factor v u ≤ 128 := by
  have hu' := hr u hu
  rw [← add_sum_erase r _ hu]
  have diag : A.factor u u * A.factor u u ≤ 1 := by
    have h : A.factor u u ≤ 1 := by
      unfold factor
      split
      · exact pow_le_one₀ (by norm_num) (by norm_num)
      · norm_num
    exact mul_le_one₀ h (A.factor_nn _ _) h
  refine le_trans (add_le_add diag ?_) (show (1:ℝ) + 64 ≤ 128 by norm_num)
  let t := (r.erase u).filter (A.Good u)
  have good (v : Path) (hv : v ∈ t) := (mem_filter.mp hv).2
  have hinj : Set.InjOn (code n u) ↑t := by
    intro v hv w hw he
    exact A.code_inj hu' (good _ hv) (good _ hw) he
  have hsub : t.image (code n u) ⊆
      (range (n+1) ×ˢ (range (n+1) ×ˢ (univ : Finset (Bool × Bool)))) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    simp only [code,mem_product,mem_range,mem_univ,and_true]
    have := hu'.1
    have := (good _ hv).1.1
    unfold dist
    omega
  calc
    _ = ∑ v ∈ t, A.factor u v * A.factor v u := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro v hv h
      obtain ⟨hn,hv'⟩ := mem_erase.mp hv
      have hh : ¬ (A.q u ∩ A.q v).Nonempty :=
        fun e => h (mem_filter.mpr ⟨hv,hr _ hv',hn,e⟩)
      simp [factor,hh]
    _ = ∑ p ∈ t.image (code n u), score p := by
      rw [sum_image hinj]
      refine sum_congr rfl fun v hv => ?_
      have h := (good _ hv).2.2
      simp only [score,code,factor,inter_comm (A.q v) (A.q u),if_pos h]
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub
      (f := score) (fun _ _ _ => by unfold score; positivity)).trans (score_bound _)

variable [Fintype X]

theorem bound (μ : ℝ) (W : Path → X → ℝ) (χ : I → X → ℂ) (hμ : 0 ≤ μ)
    (hW : ∀ u : Path, u.length ≤ n → ∀ z, 0 ≤ W u z ∧ W u z ≤ 1)
    (hχ : ∀ t ⊆ A.s, ∀ f : I → ℂ, μ * ∑ z : X, ‖∑ a ∈ t, f a * χ a z‖ ^ 2 ≤
      ∑ a ∈ t, ‖f a‖^2)
    (hC : Compression μ W χ A.s A.α) (hu : A.Root u) (hv : A.Root v) (f : I → ℂ) :
    energy μ W χ u (A.q u ∩ A.q v) f ≤ A.factor u v ^ 2 *
      ∑ a ∈ A.q u ∩ A.q v, ‖f a‖ ^ 2 := by
  by_cases hn : (A.q u ∩ A.q v).Nonempty
  · let d := (common u v).length + 1
    let p := u.take d
    have hp : p <+: u := List.take_prefix _ _
    have hp' := hp.length_le.trans hu.1
    have hd : u.length - p.length = dist u v := by
      simp only [p,List.length_take,d,dist]
      omega
    let t := A.q u ∩ A.q v
    have ht : t ⊆ A.s := inter_subset_left.trans (A.sub u)
    have hproj (a : I) (ha : a ∈ t) (b : I) (hb : b ∈ t)
        (w : Vertex n) (hw : p <+: w.val) (hw' : w.val <+: u) (hw'' : w.val ≠ u) :
        A.α a w = A.α b w := by
      apply A.shared _ _ hv a ha b hb
      intro h
      have := common_max hw' h
      have h1 := hw.length_le
      have h2 := hw'.length_le
      have h3 : w.val.length ≠ u.length := fun he => hw'' (hw'.eq_of_length he)
      simp only [p,List.length_take,d] at h1
      omega
    have hene : energy μ W χ p t f ≤ ∑ a ∈ t, ‖f a‖ ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hμ) (hχ t ht f)
      intro z _
      exact mul_le_of_le_one_left (sq_nonneg _) (hW _ hp' z).2
    rw [compress_energy μ W χ A.s A.α hC p u hu.1 hp t ht hproj f,hd,
      factor,if_pos hn,← pow_mul,mul_comm (dist u v) 2,pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hene
      (mul_nonneg hμ (sum_nonneg fun z _ => mul_nonneg (hW _ hp' z).1 (sq_nonneg _)))
      (by positivity)
  · simp [energy,not_nonempty_iff_eq_empty.mp hn]

end Labels

theorem ordered [Fintype X] (n : ℕ) (s : Finset I) (α β : I → Vertex n → ℤ)
    (L : Finset Path) (μ : ℝ) (W : Path → X → ℝ) (χ : I → X → ℂ)
    (hL : ∀ l ∈ L, l.length = n)
    (hμ : 0 ≤ μ) (hW : ∀ u : Path, u.length ≤ n → ∀ z, 0 ≤ W u z ∧ W u z ≤ 1)
    (hχ : ∀ t ⊆ s, ∀ f : I → ℂ, μ * ∑ z : X, ‖∑ a ∈ t, f a * χ a z‖ ^ 2 ≤
      ∑ a ∈ t, ‖f a‖^2)
    (hC : Compression μ W χ s α)
    (hα : ∀ a ∈ s, Positive (x n) (α a))
    (hβ : ∀ a ∈ s, Positive (y n) (β a))
    (hγ : ∀ a ∈ s, ∀ b ∈ s, ∀ v, α a v + β a v = α b v + β b v)
    (f : I → ℂ) : ∑ l ∈ L, energy μ W χ l (s.filter (Q (x n) (y n) α β l)) f ≤
      128 * ∑ a ∈ s, ‖f a‖ ^ 2 := by
  let A : Labels n I := ⟨s,α,β,hα,hβ,hγ⟩
  obtain ⟨r,hr,hred⟩ := A.reduce L μ W χ hL hμ hW hC f
  apply hred.trans
  have hK (u : Path) (hu : u ∈ r) (v : Path) (hv : v ∈ r) (g : I → ℂ) :
      Stack.mass univ (Stack.act (Stack.kernel μ W χ u) (A.q u ∩ A.q v) g) ≤
      (A.factor u v)^2 * Stack.mass (A.q u ∩ A.q v) g := by
    rw [Stack.act_energy μ W χ _ _ _ hμ (fun z => (hW u (hr _ hu).1 z).1)]
    exact A.bound μ W χ hμ hW hχ hC (hr _ hu) (hr _ hv) g
  refine le_trans (le_of_eq ?_) (Stack.stacked (Stack.kernel μ W χ) A.q A.s univ r A.factor 128
    (by norm_num) A.factor_nn (fun u _ => A.sub u) hK (fun _ => A.row r hr) f)
  exact sum_congr rfl fun u hu =>
    (Stack.act_energy μ W χ _ _ _ hμ (fun z => (hW u (hr _ hu).1 z).1)).symm

end Quilt.Ordered
end

/-! ## Weights -/

noncomputable section
namespace Bidisc.Weights
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- The complexification of a real circle function. -/
def complexify (f : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℂ) :=
  ⟨fun x => f x, by fun_prop⟩

abbrev Trig := Submodule.span ℂ (Set.range (fourier (T := 1)))

/-- The polynomial away from the root, normalized to have mean one half. -/
structure Weight where
  p : C(UnitAddCircle, ℝ)
  trig : complexify p ∈ Trig
  bounds : ∀ t, p t ∈ Set.Icc (0:ℝ) 1
  mean : (∫ t, p t) = 1/2

private theorem trig_star {g : C(UnitAddCircle, ℂ)} (hg : g ∈ Trig) : star g ∈ Trig := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨j,rfl⟩ := h
    have e : star (fourier (T := 1) j) = fourier (-j) := by
      ext1 t
      exact fourier_neg.symm
    rw [e]
    exact Submodule.subset_span ⟨_,rfl⟩
  | zero => rw [star_zero]; exact Trig.zero_mem
  | add g h _ _ ih ik => rw [star_add]; exact Trig.add_mem ih ik
  | smul a g _ ih => rw [star_smul]; exact Trig.smul_mem _ ih

/-- Add ε to the real part of an approximant of error < ε. -/
private theorem majorize (f : C(UnitAddCircle, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(UnitAddCircle, ℝ), complexify g ∈ Trig ∧
      ∀ t, f t ≤ g t ∧ g t ≤ f t + 2*ε := by
  have H : complexify f ∈ closure (↑Trig : Set C(UnitAddCircle, ℂ)) := by
    change complexify f ∈ Trig.topologicalClosure
    rw [Trig, span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨u,hu,h⟩ := Metric.mem_closure_iff.mp H ε hε
  let g : C(UnitAddCircle, ℝ) := ⟨fun t => (u t).re + ε, by fun_prop⟩
  refine ⟨g,?_,?_⟩
  · have e : complexify g = (2:ℂ)⁻¹ • (u + star u) + (ε:ℂ) • fourier 0 := by
      ext1 t
      change ((u t).re + ε : ℝ) = ((2:ℂ)⁻¹ * (u t + conj (u t)) + (ε:ℂ)*fourier 0 t)
      rw [Complex.add_conj, fourier_zero]
      push_cast
      ring
    rw [e]
    exact Trig.add_mem (Trig.smul_mem _ (Trig.add_mem hu (trig_star hu)))
      (Trig.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩))
  · intro t
    have ht := (ContinuousMap.dist_apply_le_dist (f := complexify f) (g := u) t).trans_lt h
    rw [dist_eq_norm] at ht
    have hv := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt ht)
    change -ε < ((f t : ℂ) - u t).re ∧ ((f t : ℂ) - u t).re < ε at hv
    simp only [Complex.sub_re,Complex.ofReal_re] at hv
    change f t ≤ (u t).re + ε ∧ (u t).re + ε ≤ f t + 2*ε
    constructor <;> linarith

private def arc (r : ℝ) := Metric.closedBall (0 : UnitAddCircle) r

private theorem arc_measurable (r : ℝ) : MeasurableSet (arc r) := measurableSet_closedBall

private theorem arc_length {r : ℝ} (h₁ : 0 ≤ r) (h₂ : 2*r ≤ 1) :
    (∫ t : UnitAddCircle, (arc r).indicator (1 : UnitAddCircle → ℝ) t) = 2*r := by
  rw [integral_indicator_one (arc_measurable _),Measure.real]
  have h := AddCircle.volume_closedBall 1 (x := 0) r
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
    min_eq_right h₂] at h
  change (haarAddCircle (Metric.closedBall (0 : UnitAddCircle) r)).toReal = _
  rw [h,ENNReal.toReal_ofReal (by positivity)]

/-- Instead of a Fejér mean one may majorize a continuous cutoff on a slightly
larger arc and then divide by twice the integral. The lower bound on this
integral ensures that the normalized polynomial is bounded above by one. -/
theorem exists_weight {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/8) :
    ∃ P : Weight, ∀ t, ‖t‖ ≤ 1/4 + ε → 1/(1+12*ε) ≤ P.p t := by
  let f : C(UnitAddCircle, ℝ) :=
    ⟨fun t => min 1 (max 0 ((1/4 + 2*ε - ‖t‖)/ε)), by fun_prop⟩
  have hf (t) : 0 ≤ f t ∧ f t ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hi {t} (ht : ‖t‖ ≤ 1/4 + ε) : f t = 1 :=
    min_eq_left (le_max_of_le_right ((le_div_iff₀ hε).2 (by linarith)))
  have ho {t} (ht : 1/4 + 2*ε < ‖t‖) : f t = 0 := by
    change min 1 (max 0 ((1/4 + 2*ε - ‖t‖)/ε)) = 0
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),min_eq_right zero_le_one]
  obtain ⟨g,hg,h⟩ := majorize f hε
  let m := ∫ t, g t
  have hind (r : ℝ) : Integrable ((arc r).indicator (1 : UnitAddCircle → ℝ)) :=
    (integrable_const (1:ℝ)).indicator (arc_measurable r)
  have hlo : 1/2 + 2*ε ≤ m := by
    have H := integral_mono (hind (1/4 + ε)) (int_cont g.continuous) (by
      intro t
      by_cases ht : t ∈ arc (1/4 + ε)
      · rw [Set.indicator_of_mem ht,Pi.one_apply]
        exact (hi (t := t) (by simpa [arc,Metric.mem_closedBall] using ht)).symm.le.trans (h t).1
      · rw [Set.indicator_of_not_mem ht]
        exact (hf t).1.trans (h t).1)
    rw [arc_length (by positivity) (by linarith)] at H
    unfold m
    linarith
  have hhi : m ≤ 1/2 + 6*ε := by
    have H := integral_mono (int_cont g.continuous)
      ((hind (1/4 + 2*ε)).add (integrable_const (2*ε))) (by
        intro t
        rw [Pi.add_apply]
        refine (h t).2.trans (add_le_add_right ?_ _)
        by_cases ht : t ∈ arc (1/4 + 2*ε)
        · rw [Set.indicator_of_mem ht,Pi.one_apply]
          exact (hf t).2
        · rw [Set.indicator_of_not_mem ht]
          exact (ho (by simpa [arc,Metric.mem_closedBall] using ht)).le)
    simp only [Pi.add_apply] at H
    rw [integral_add (hind _) (integrable_const _), arc_length (by positivity) (by linarith),
      integral_const,measureReal_univ_eq_one,one_smul] at H
    unfold m
    linarith
  have hm : 0 < m := by linarith
  have hd : 0 < 2*m := by positivity
  let p : C(UnitAddCircle, ℝ) := ⟨fun t => g t/(2*m), by fun_prop⟩
  refine ⟨⟨p,?_,?_,?_⟩,?_⟩
  · have E : complexify p = ((2*m : ℝ):ℂ)⁻¹ • complexify g := by
      ext1 t
      change ((g t / (2*m) : ℝ) : ℂ) = ((2*m : ℝ):ℂ)⁻¹ * (g t : ℂ)
      rw [Complex.ofReal_div, div_eq_inv_mul]
    rw [E]
    exact Trig.smul_mem _ hg
  · intro t
    exact ⟨div_nonneg ((hf t).1.trans (h t).1) hd.le,
      (div_le_iff₀ hd).mpr (by linarith [(hf t).2,(h t).2])⟩
  · change (∫ t, g t / (2*m)) = 1/2
    rw [integral_div]
    change m / (2*m) = 1/2
    field_simp; ring
  · intro t ht
    change 1/(1+12*ε) ≤ g t/(2*m)
    have hgt := (hi ht).symm.le.trans (h t).1
    exact (one_div_le_one_div_of_le hd (by linarith : 2*m ≤ 1+12*ε)).trans
      (div_le_div_of_nonneg_right hgt hd.le)

theorem eventually_weight (n : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∃ P : Weight, ∀ t, ‖t‖ ≤ 1/4 + 1/(q:ℝ) → 1/2 ≤ (P.p t)^n := by
  have h := tendsto_one_div_atTop_nhds_zero_nat
  have hb : Tendsto (fun q : ℕ => (1 / (1 + 12 * (1/(q:ℝ))))^n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).div
      (tendsto_const_nhds.add (h.const_mul 12)) (by norm_num : (1:ℝ)+12*0 ≠ 0)).pow n
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    hb.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))] with q hq he hh
  obtain ⟨P,hP⟩ := exists_weight (by positivity : 0 < 1 / (q:ℝ)) he.le
  exact ⟨P,fun t ht => hh.le.trans (pow_le_pow_left₀ (by positivity) (hP t ht) _)⟩

theorem Weight.finite_expansion (P : Weight) :
    ∃ (D : ℕ) (c : ℤ → ℂ), c 0 = 1/2 ∧
      ∀ t, (P.p t : ℂ) = ∑ j ∈ Icc (-(D:ℤ)) D, c j * fourier j t := by
  have hp := P.trig
  rw [Trig, ← Finsupp.range_linearCombination] at hp
  obtain ⟨c,hc⟩ := hp
  let D := c.support.sup Int.natAbs
  have h (t) : (P.p t : ℂ) = ∑ j ∈ Icc (-(D:ℤ)) D, c j * fourier j t := by
    change complexify P.p t = _
    rw [← hc,Finsupp.linearCombination_apply,Finsupp.sum,ContinuousMap.sum_apply]
    apply sum_subset
    · intro j hj
      have hh : j.natAbs ≤ D := Finset.le_sup hj
      rw [mem_Icc]
      omega
    · intro j _ hj
      rw [show c j = 0 from by simpa using hj, zero_smul,ContinuousMap.zero_apply]
  refine ⟨D,c,?_,h⟩
  have e (j : ℤ) : (∫ t : UnitAddCircle, fourier j t) = if j=0 then 1 else 0 := by
    have H := orthonormal_iff_ite.mp (orthonormal_fourier (T := 1)) 0 j
    rw [ContinuousMap.inner_toLp (@haarAddCircle 1 _) (fourier 0) (fourier j)] at H
    simpa only [fourier_zero,map_one,mul_one,eq_comm (a := (0 : ℤ))] using H
  have hm := integral_complex_ofReal (μ := volume) (f := P.p)
  rw [P.mean] at hm
  simp_rw [h] at hm
  rw [integral_finset_sum _ (fun j _ => int_cont (by fun_prop))] at hm
  simp only [integral_const_mul,e,mul_ite,mul_one,mul_zero] at hm
  simpa using hm

def Weight.D (P : Weight) : ℕ := P.finite_expansion.choose
def Weight.c (P : Weight) (j : ℤ) : ℂ := if |j| ≤ (P.D:ℤ) then P.finite_expansion.choose_spec.choose j else 0

theorem Weight.c_vanish (P : Weight) {j : ℤ} (hj : (P.D:ℤ) < |j|) : P.c j = 0 := by
  simp [c,not_le.mpr hj]

theorem Weight.c_zero (P : Weight) : P.c 0 = 1/2 :=
  by simpa [c] using P.finite_expansion.choose_spec.choose_spec.1

theorem Weight.expand (P : Weight) (t : UnitAddCircle) :
    (P.p t : ℂ) = ∑ j ∈ Icc (-(P.D:ℤ)) P.D, P.c j * fourier j t :=
  by
    rw [P.finite_expansion.choose_spec.choose_spec.2 t]
    exact sum_congr rfl fun j hj => by rw [c,if_pos (abs_le.mpr (mem_Icc.mp hj))]

/-- The selected digit pairs force the difference of the phases into the
inner arc. -/
theorem arc_of_digits {q : ℕ} [NeZero q] (hq : 4 ∣ q) (x y : ℝ)
    (h : (⌊(q:ℝ) * Int.fract x⌋ - ⌊(q:ℝ) * Int.fract y⌋ +
        ((q/4:ℕ) : ZMod q)).val < q/2) :
    ‖(x : UnitAddCircle) - (y : UnitAddCircle)‖ ≤ 1/4 + 1/(q:ℝ) := by
  let a := ⌊(q:ℝ) * Int.fract x⌋
  let b := ⌊(q:ℝ) * Int.fract y⌋
  let r := ((a : ZMod q) - b + ((q/4 : ℕ) : ZMod q)).val
  have hr : r < q/2 := h
  have hd : (q:ℤ) ∣ a - b + (q/4 : ℕ) - r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast]
    rw [show (r : ZMod q) = _ from ZMod.natCast_zmod_val _,sub_self]
  obtain ⟨k,hk⟩ := hd
  have he : (a:ℝ) - b + ((q/4:ℕ):ℝ) - r = q * (k:ℝ) := by
    have hk' := congrArg (Int.cast (R := ℝ)) hk
    simpa only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_mul] using hk'
  have hq' : ((q/4:ℕ):ℝ) * 4 = q := by exact_mod_cast Nat.div_mul_cancel hq
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hr' : (r:ℝ)*2 ≤ q := by exact_mod_cast (show r*2 ≤ q by omega)
  have hlo : (a:ℝ) ≤ q * Int.fract x := Int.floor_le _
  have hhi : q * Int.fract x < (a:ℝ) + 1 := Int.lt_floor_add_one _
  have glo : (b:ℝ) ≤ q * Int.fract y := Int.floor_le _
  have ghi : q * Int.fract y < (b:ℝ) + 1 := Int.lt_floor_add_one _
  have E : |Int.fract x - Int.fract y - k| ≤ 1/4 + 1/(q:ℝ) := by
    rw [abs_le]
    constructor
    · apply (mul_le_mul_iff_of_pos_left hq0).mp
      rw [mul_neg,mul_add,mul_one_div_cancel hq0.ne']
      linarith [(Nat.cast_nonneg (α:=ℝ) r)]
    · apply (mul_le_mul_iff_of_pos_left hq0).mp
      rw [mul_add,mul_one_div_cancel hq0.ne']
      linarith
  have he' : ((k:ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨k,by simp⟩
  have hx : (((Int.fract x - Int.fract y - k : ℝ)) : UnitAddCircle) =
      (x : UnitAddCircle) - (y : UnitAddCircle) := by
    rw [AddCircle.coe_sub,AddCircle.coe_sub,coe_fract,coe_fract,he',sub_zero]
  have hq4 : (4:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hq
  rw [← hx, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2]
  · exact E
  · rw [abs_of_pos (by norm_num : (0:ℝ)<1)]
    exact E.trans (by linarith [one_div_le_one_div_of_le (by norm_num) hq4])

end Bidisc.Weights
end

/-! ## QuiltWeights -/

noncomputable section
namespace Bidisc.Weights
open Quilt Quilt.Ordered Quilt.Transfer Finset AddCircle UnitAddTorus
open scoped ComplexConjugate Classical

variable {n : ℕ}

/-- Strict ancestors in the tree of depth n+1. -/
def anc (n : ℕ) (u : Path) : Finset (Vertex n) :=
  univ.filter (fun v => v.val <+: u ∧ v.val ≠ u)

@[simp] theorem mem_anc {u : Path} {v : Vertex n} :
    v ∈ anc n u ↔ v.val <+: u ∧ v.val ≠ u := by simp [anc]

theorem anc_card (u : Path) (hu : u.length ≤ n+1) : (anc n u).card = u.length := by
  refine Eq.trans ?_ (card_range _)
  apply card_bij (fun v _ => v.val.length)
  · intro v hv
    rw [mem_anc] at hv
    exact mem_range.mpr (lt_of_not_ge fun h => hv.2 (hv.1.eq_of_length_le h))
  · intro v hv w hw he
    rw [mem_anc] at hv hw
    exact Subtype.ext ((List.prefix_iff_eq_take.mp hv.1).trans
      (by rw [he]; exact (List.prefix_iff_eq_take.mp hw.1).symm))
  · intro j hj
    rw [mem_range] at hj
    have e : (u.take j).length = j := by simp [min_eq_left hj.le]
    refine ⟨⟨u.take j,by omega⟩,mem_anc.mpr ⟨List.take_prefix _ _,?_⟩,e⟩
    exact fun h => hj.ne (e.symm.trans (congrArg List.length h))

private theorem pref_compare {u v w : Path} (h : u <+: w) (g : v <+: w)
    (e : u.length ≤ v.length) : u <+: v := by
  rw [List.prefix_iff_eq_take]
  conv_rhs => rhs; rw [List.prefix_iff_eq_take.mp g]
  rw [List.take_take,min_eq_left e]
  exact List.prefix_iff_eq_take.mp h

theorem anc_subset {u w : Path} (h : u <+: w) : anc n u ⊆ anc n w := by
  intro v hv
  rw [mem_anc] at hv ⊢
  exact ⟨hv.1.trans h,fun e => hv.2 (hv.1.eq_of_length_le (e.symm ▸ h.length_le))⟩

namespace Weight
variable (P : Weight)

def factor (u : Path) (v : Vertex n) (t : UnitAddCircle) : ℝ :=
  if v ∈ anc n u then (if v.val = [] then 1/2 else P.p t) else 1

def cfactor (u : Path) (v : Vertex n) (j : ℤ) : ℂ :=
  if v ∈ anc n u then (if v.val = [] then (if j=0 then 1/2 else 0) else P.c j)
  else if j=0 then 1 else 0

def W (u : Path) (z : UnitAddTorus (Vertex n)) : ℝ := ∏ v, P.factor u v (z v)
def coeff (u : Path) (a : A n) : ℂ := ∏ v, P.cfactor u v (a v)
def sup (n : ℕ) (u : Path) : Finset (A n) :=
  (B n P.D).filter (fun a => P.coeff u a ≠ 0)

theorem bounds_W (u : Path) (z : UnitAddTorus (Vertex n)) :
    0 ≤ P.W u z ∧ P.W u z ≤ 1 := by
  have H (v : Vertex n) : P.factor u v (z v) ∈ Set.Icc (0:ℝ) 1 := by
    unfold factor
    split_ifs <;> first | exact P.bounds _ | norm_num
  exact ⟨prod_nonneg (fun v _ => (H v).1),prod_le_one (fun v _ => (H v).1) (fun v _ => (H v).2)⟩

theorem sup_spec (u : Path) (a : A n) (ha : a ∈ P.sup n u) :
    a ∈ B n P.D ∧ ∀ v, ¬ ((v : Vertex n).val <+: u ∧ v.val ≠ u) → a v = 0 := by
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  refine ⟨ha,fun v hv => ?_⟩
  by_contra ht
  apply hc
  exact prod_eq_zero (mem_univ v) (by simp [cfactor,hv,ht])

theorem coeff_zero (u : Path) (a : A n) (ha : a ∉ P.sup n u) : P.coeff u a = 0 := by
  by_cases hb : a ∈ B n P.D
  · simpa [sup,hb] using ha
  · rw [mem_B] at hb
    push_neg at hb
    obtain ⟨v,hv⟩ := hb
    have hn : a v ≠ 0 := by intro h; rw [h, abs_zero] at hv; omega
    apply prod_eq_zero (mem_univ v)
    unfold cfactor
    split_ifs <;> try contradiction
    all_goals try rfl
    exact P.c_vanish hv

theorem expand_factor (u : Path) (v : Vertex n) (t : UnitAddCircle) :
    (P.factor u v t : ℂ) = ∑ j ∈ Icc (-(P.D:ℤ)) P.D, P.cfactor u v j * fourier j t := by
  unfold factor cfactor
  by_cases h : v ∈ anc n u
  · by_cases g : v.val = []
    · simp only [if_pos h,if_pos g,ite_mul,zero_mul,sum_ite_eq']
      simp only [mem_Icc,neg_nonpos,Nat.cast_nonneg,and_self,if_true,fourier_zero,mul_one]
      norm_num
    · simp only [if_pos h,if_neg g]
      exact P.expand _
  · simp only [if_neg h,ite_mul,zero_mul,sum_ite_eq']
    simp only [mem_Icc,neg_nonpos,Nat.cast_nonneg,and_self,if_true,fourier_zero,mul_one]
    norm_num

theorem expand_W (u : Path) (z : UnitAddTorus (Vertex n)) :
    (P.W u z : ℂ) = ∑ a ∈ P.sup n u, P.coeff u a * mFourier a z := by
  have e := sum_subset (filter_subset (fun a => P.coeff u a ≠ 0) (B n P.D))
    (f := fun a => P.coeff u a * mFourier a z)
    (fun a _ h => by dsimp only; rw [P.coeff_zero u a h,zero_mul])
  rw [sup,e,W,Complex.ofReal_prod]
  simp only [P.expand_factor,coeff,mFourier,ContinuousMap.coe_mk,← prod_mul_distrib]
  exact (sum_prod_piFinset _ (fun v j => P.cfactor u v j * fourier j (z v))).symm

theorem compress_coeff {u v : Path} (hv : v.length ≤ n) (hu : u <+: v) (d : A n)
    (hd : ∀ w : Vertex n, u <+: w.val → w.val <+: v → w.val ≠ v → d w = 0) :
    P.coeff v d = (1/2:ℂ) ^ (v.length - u.length) * P.coeff u d := by
  let s := anc n v \ anc n u
  have hc : s.card = v.length - u.length := by
    unfold s
    rw [card_sdiff (anc_subset hu),anc_card v (by omega),anc_card u
      (by have := hu.length_le; omega)]
  have he (w : Vertex n) : P.cfactor v w (d w) =
      (if w ∈ s then (1/2:ℂ) else 1) * P.cfactor u w (d w) := by
    by_cases hw : w ∈ anc n v
    · by_cases hg : w ∈ anc n u
      · have hh : w ∉ s := by simp only [s,mem_sdiff,hg,not_true_eq_false,and_false,not_false_eq_true]
        rw [if_neg hh,one_mul,cfactor,cfactor,if_pos hg,if_pos hw]
      · have hs : w ∈ s := mem_sdiff.mpr ⟨hw,hg⟩
        obtain ⟨hp,hq⟩ := mem_anc.mp hw
        have hle : u.length ≤ w.val.length := by
          by_contra! e
          exact hg (mem_anc.mpr ⟨pref_compare hp hu e.le,fun h => e.ne (congrArg List.length h)⟩)
        have h0 := hd w (pref_compare hu hp hle) hp hq
        rw [if_pos hs,cfactor,cfactor,if_neg hg,if_pos hw,h0,P.c_zero]
        simp
    · have h' : w ∉ anc n u := fun h => hw (anc_subset hu h)
      have hh : w ∉ s := fun h => hw (mem_sdiff.mp h).1
      rw [if_neg hh,one_mul,cfactor,cfactor,if_neg h',if_neg hw]
  unfold coeff
  simp_rw [he,prod_mul_distrib]
  rw [← prod_filter,show univ.filter (fun w => w ∈ s) = s from by ext; simp,prod_const,hc]

/-- Pull the model back by the two preorder lacunary sequences. -/
def phases (n N : ℕ) (z w : UnitAddCircle) : UnitAddTorus (Vertex n) :=
  fun v => N^(x n v.val) • z - N^(y n v.val) • w

private theorem pull_digit (i : Path → ℕ) (N : ℕ) (a : A n) (z : UnitAddCircle) :
    ∏ v, fourier (a v) (N^(i v.val) • z) = fourier (digit i N a) z := by
  unfold digit
  induction (univ : Finset (Vertex n)) using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,fourier_zero]
  | @insert v s h ih =>
    rw [prod_insert h,sum_insert h,fourier_add,ih]
    congr 1
    rw [fourier_apply,fourier_apply,← natCast_zsmul,Int.natCast_pow,mul_smul]

theorem pull_char (N : ℕ) (a : A n) (z w : UnitAddCircle) :
    mFourier a (phases n N z w) =
      fourier (Φ N a).1 z * fourier (Φ N a).2 w := by
  simp only [Φ,mFourier,phases,ContinuousMap.coe_mk,fourier_neg,
    ← pull_digit,map_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  rw [← fourier_neg,fourier_apply,fourier_apply,fourier_apply,smul_sub,neg_smul,
    sub_eq_add_neg,AddCircle.toCircle_add,Circle.coe_mul]

theorem expand_pull (u : Path) (n N : ℕ) (z w : UnitAddCircle) :
    (P.W u (phases n N z w) : ℂ) = ∑ a ∈ P.sup n u, P.coeff u a *
        (fourier (Φ N a).1 z * fourier (Φ N a).2 w) := by
  simp only [P.expand_W,pull_char]
end Weight
end Bidisc.Weights
end

/-! ## WeightGrid -/

noncomputable section
namespace Bidisc.Weights
open Quilt Quilt.Ordered Quilt.Transfer Finset AddCircle UnitAddTorus Bidisc.Sampling
open scoped ComplexConjugate Classical

variable {n k r : ℕ}

abbrev X (n k : ℕ) := Vertex n → Fin k
def grid (z : X n k) : UnitAddTorus (Vertex n) := fun v => center k (z v).val
def μ (n k : ℕ) : ℝ := ((k : ℝ)^Fintype.card (Vertex n))⁻¹
def χ (a : A n) (z : X n k) : ℂ := mFourier a (grid z)

theorem μ_nonneg (n k : ℕ) : 0 ≤ μ n k := by unfold μ; positivity

theorem χ_zero (a : A n) (ha : a ≠ 0) (h : ∀ v, |a v| < (k:ℤ)) :
    ∑ z : X n k, χ a z = 0 := by
  obtain ⟨v,hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  simp only [χ,mFourier,grid,ContinuousMap.coe_mk]
  rw [← Fintype.prod_sum (fun v (j : Fin k) => fourier (a v) (center k j.val))]
  apply prod_eq_zero (mem_univ v)
  apply center_fourier_zero_fin
  · omega
  · have := abs_lt.mp (h v)
    omega

theorem χ_mean (hk : 0 < k) (a : A n) (h : ∀ v, |a v| < (k:ℤ)) :
    (μ n k:ℂ) * ∑ z : X n k, χ a z = if a=0 then 1 else 0 := by
  split_ifs with ha
  · subst a
    simp [χ,mFourier_zero,X,Fintype.card_fun,μ,hk.ne']
  · rw [χ_zero a ha h,mul_zero]

theorem χ_sub (a b : A n) (z : X n k) :
    χ a z * conj (χ b z) = χ (a-b) z := by
  simp only [χ,sub_eq_add_neg,mFourier_add,mFourier_neg]

theorem orthogonal (hk : 2*r < k) :
    ∀ a ∈ B n r, ∀ b ∈ B n r, (μ n k:ℂ) * ∑ z : X n k,
      χ a z * conj (χ b z) = if a=b then 1 else 0 := by
  intro a ha b hb
  simp_rw [χ_sub]
  rw [χ_mean (by omega)]
  · simp only [sub_eq_zero]
  intro v
  have ea := abs_le.mp (mem_B.mp ha v)
  have eb := abs_le.mp (mem_B.mp hb v)
  rw [Pi.sub_apply,abs_lt]
  omega

namespace Weight
variable (P : Weight)

/-- Exactness of midpoint quadrature at all the needed frequencies. -/
theorem moment_grid (hk : 2*r + P.D < k) (u : Path) (a : A n) (ha : a ∈ B n r)
    (b : A n) (hb : b ∈ B n r) :
    Quilt.Ordered.moment (μ n k) (fun u (z : X n k) => P.W u (grid z)) χ u a b = P.coeff u (b-a) := by
  have h (d : A n) (hd : d ∈ P.sup n u) :
      (μ n k:ℂ) * ∑ z : X n k, P.coeff u d * χ d z * (χ a z * conj (χ b z)) =
        if d=b-a then P.coeff u d else 0 := by
    have e (z : X n k) : χ d z * (χ a z * conj (χ b z)) = χ (d+(a-b)) z := by
      rw [χ_sub]
      exact mFourier_add.symm
    have hbound (v) : |(d+(a-b)) v| < (k:ℤ) := by
      have ea := abs_le.mp (mem_B.mp ha v)
      have eb := abs_le.mp (mem_B.mp hb v)
      have ed := abs_le.mp (mem_B.mp (P.sup_spec u d hd).1 v)
      rw [Pi.add_apply,Pi.sub_apply,abs_lt]
      omega
    simp_rw [mul_assoc (P.coeff u d) (χ d _),e,← mul_sum]
    rw [mul_left_comm,χ_mean (by omega) _ hbound]
    simp only [
      show d+(a-b)=0 ↔ d=b-a by rw [← neg_sub b a, ← sub_eq_add_neg,sub_eq_zero] ]
    simp [mul_ite]
  unfold Quilt.Ordered.moment
  simp only [P.expand_W,sum_mul]
  rw [sum_comm,mul_sum]
  refine Eq.trans (sum_congr rfl h) ?_
  rw [sum_ite_eq']
  split_ifs with hd
  · rfl
  · exact (P.coeff_zero u _ hd).symm

theorem compression_grid (hk : 2*r + P.D < k) (t : A n) :
    Compression (μ n k) (fun u (z : X n k) => P.W u (grid z)) χ (B n r)
      (fun a v => a v - t v) := by
  intro u v hv hu a ha b hb hd
  rw [P.moment_grid hk v a ha b hb,P.moment_grid hk u a ha b hb]
  push_cast
  apply P.compress_coeff hv hu
  intro w h₁ h₂ h₃
  have ew := hd w h₁ h₂ h₃
  change a w - t w = b w - t w at ew
  rw [Pi.sub_apply]
  omega
end Weight
end Bidisc.Weights
end

/-! ## GridGram -/

noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def mode (z w : UnitAddCircle) (x : ℤ × ℤ) := fourier x.1 z * fourier x.2 w

def grid (s t : ℕ) := range s ×ˢ range t

def wave (s t : ℕ) (k : ℕ × ℕ) := mode (center s k.1) (center t k.2)

theorem mode_add (z w : UnitAddCircle) (x y : ℤ × ℤ) :
    mode z w (x+y) = mode z w x * mode z w y := by
  simp only [mode,Prod.fst_add,Prod.snd_add,fourier_add]
  ring

theorem mode_norm (z w : UnitAddCircle) (x : ℤ × ℤ) :
    ‖mode z w x‖ = 1 := by
  simp [mode]

theorem wave_orth {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (x y : ℤ × ℤ)
    (h : ¬ ((s:ℤ) ∣ x.1-y.1 ∧ (t:ℤ) ∣ x.2-y.2)) :
    ∑ k ∈ grid s t, wave s t k x * conj (wave s t k y) = 0 := by
  have he (k : ℕ × ℕ) : wave s t k x * conj (wave s t k y) =
      fourier (x.1-y.1) (center s k.1) * fourier (x.2-y.2) (center t k.2) := by
    simp only [wave,mode,map_mul,sub_eq_add_neg,fourier_add,fourier_neg]
    ring
  simp_rw [he]
  rw [grid,sum_product]
  simp_rw [← mul_sum,← sum_mul]
  by_cases hd : (s:ℤ) ∣ x.1-y.1
  · rw [center_fourier_zero ht (fun h' => h ⟨hd,h'⟩),mul_zero]
  · rw [center_fourier_zero hs hd,zero_mul]

private theorem grid_expand {I : Type*} (S : Finset I) (s t : ℕ)
    (c : I → ℂ) (v : I → ℤ × ℤ) :
    ((∑ k ∈ grid s t, ‖∑ x ∈ S, c x * wave s t k (v x)‖^2 : ℝ) : ℂ) =
    ∑ x ∈ S, ∑ y ∈ S, c x * conj (c y) *
      ∑ k ∈ grid s t, wave s t k (v x) * conj (wave s t k (v y)) := by
  simp_rw [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,map_mul,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro k _
  ring

private theorem grid_abs {I : Type*} (S : Finset I) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (c : I → ℂ) (v : I → ℤ × ℤ) (R : I → I → Prop) [∀ x, DecidablePred (R x)]
    (hR : ∀ x ∈ S, ∀ y ∈ S, (s:ℤ) ∣ (v x).1-(v y).1 → (t:ℤ) ∣ (v x).2-(v y).2 → R x y) :
    ∑ k ∈ grid s t, ‖∑ x ∈ S, c x * wave s t k (v x)‖^2 ≤
      ((s:ℝ)*t) * ∑ x ∈ S, ∑ y ∈ S, if R x y then ‖c x‖ * ‖c y‖ else 0 := by
  rw [← Real.norm_of_nonneg (show 0 ≤ ∑ k ∈ grid s t,
      ‖∑ x ∈ S, c x * wave s t k (v x)‖^2 by positivity),
    ← Complex.norm_real,grid_expand,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro x hx
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro y hy
  split
  · rw [norm_mul,norm_mul,Complex.norm_conj,mul_comm ((s:ℝ)*t)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sum_le _ _).trans
    simp only [wave,norm_mul,Complex.norm_conj,mode_norm,one_mul,sum_const,nsmul_eq_mul,mul_one,
      grid,card_product,card_range,Nat.cast_mul]
    exact le_rfl
  · rename_i h
    rw [wave_orth hs ht _ _ (fun h' => h (hR x hx y hy h'.1 h'.2))]
    simp

theorem grid_bound {I : Type*} (S : Finset I) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (d f : I → ℂ) (v : I → ℤ × ℤ) (R : I → I → Prop) [∀ x, DecidablePred (R x)]
    (sym : ∀ x y, R x y → R y x)
    (hR : ∀ x ∈ S, ∀ y ∈ S, (s:ℤ) ∣ (v x).1-(v y).1 → (t:ℤ) ∣ (v x).2-(v y).2 → R x y)
    (B : ℝ) (hB : ∀ x ∈ S, ∑ y ∈ S.filter (R x), ‖d y‖ ≤ B) :
    ((s:ℝ)*t)⁻¹ * ∑ k ∈ grid s t, ‖∑ x ∈ S, d x * f x * wave s t k (v x)‖^2 ≤
      B * ∑ x ∈ S, ‖d x‖ * ‖f x‖^2 := by
  let T (x y : I) := if R x y then ‖d x‖ * ‖f x‖^2 * ‖d y‖ else 0
  have ht' : ∑ x ∈ S, ∑ y ∈ S, T x y ≤ B * ∑ x ∈ S, ‖d x‖ * ‖f x‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    unfold T
    rw [← sum_filter,← mul_sum,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _ hx) (by positivity)
  have he : ∑ x ∈ S, ∑ y ∈ S, (if R x y then ‖d x * f x‖ * ‖d y * f y‖ else 0) ≤
      ∑ x ∈ S, ∑ y ∈ S, (T x y + T y x) / 2 := by
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    unfold T
    by_cases h : R x y
    · rw [if_pos h,if_pos h,if_pos (sym _ _ h),norm_mul,norm_mul]
      nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg (d x)) (norm_nonneg (d y)))
        (sq_nonneg (‖f x‖ - ‖f y‖))]
    · rw [if_neg h,if_neg h,if_neg (fun h' => h (sym _ _ h'))]
      norm_num
  have hb := grid_abs S hs ht (fun x => d x * f x) v R hR
  apply (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (by positivity))).trans
  rw [← mul_assoc,inv_mul_cancel₀ (by positivity : (s:ℝ)*t ≠ 0),one_mul]
  apply he.trans
  simp_rw [← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun x y => T y x)]
  linarith

theorem grid_quadrature (S : Finset (ℤ × ℤ)) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (c : (ℤ × ℤ) → ℂ)
    (hS : ∀ x ∈ S, 2 * |x.1| < (s:ℤ) ∧ 2 * |x.2| < (t:ℤ)) :
    ((s:ℝ)*t)⁻¹ * ∑ k ∈ grid s t, ‖∑ x ∈ S, c x * wave s t k x‖^2 ≤
      ∑ x ∈ S, ‖c x‖^2 := by
  have h := grid_bound S hs ht (fun _ => 1) c id Eq (fun _ _ h => h.symm)
    (fun x hx y hy h1 h2 => ?_) 1 (fun x hx => ?_)
  · simpa only [id_eq,one_mul,norm_one] using h
  · have hxa := abs_le.mp (le_refl |x.1|)
    have hxb := abs_le.mp (le_refl |x.2|)
    have hya := abs_le.mp (le_refl |y.1|)
    have hyb := abs_le.mp (le_refl |y.2|)
    have hxv := hS x hx
    have hyv := hS y hy
    exact Prod.ext (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by simp only [id_eq] at *; omega)))
      (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h2 (by simp only [id_eq] at *; omega)))
  · rw [sum_filter,sum_eq_single_of_mem x hx]
    · simp
    · intro y _ h
      simp [Ne.symm h]

end Bidisc.Sampling
end

/-! ## Radius -/

noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def radius (s : ℕ) : ℝ := Real.sqrt (1 - (s:ℝ)⁻¹)

def low (s a : ℕ) : ℝ := if 8*a < s then 1 else 0

theorem radius_mem {s : ℕ} (hs : 0 < s) : radius s ∈ Set.Ico (0:ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr
  have : 0 < (s:ℝ)⁻¹ := by positivity
  linarith

theorem low_mem (s a : ℕ) : low s a ∈ Set.Icc (0:ℝ) 1 := by
  unfold low
  split <;> simp

private theorem radius_sq {s : ℕ} (hs : 0 < s) : radius s ^ 2 = 1 - (s:ℝ)⁻¹ := by
  exact Real.sq_sqrt (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hs)))

private theorem bernoulli {s : ℕ} (hs : 0 < s) (a : ℕ) :
    radius s ^ a * (1 + (a:ℝ) * ((s:ℝ)⁻¹ / 2)) ≤ 1 := by
  have hr := radius_mem hs
  have hp := one_add_mul_le_pow (a := (s:ℝ)⁻¹ / 2) (by linarith [(show 0 < (s:ℝ)⁻¹ by positivity)]) a
  refine le_trans (mul_le_mul_of_nonneg_left hp (pow_nonneg hr.1 a)) ?_
  rw [← mul_pow]
  apply pow_le_one₀ (mul_nonneg hr.1 (by positivity))
  have h := radius_sq hs
  nlinarith [sq_nonneg (1 - radius s),mul_le_of_le_one_left
    (show (0:ℝ) ≤ (s:ℝ)⁻¹ by positivity) hr.2.le]

theorem radius_geom {s : ℕ} (hs : 0 < s) (a : ℕ) :
    radius s ^ a ≤ (2/3:ℝ) ^ (a/s) := by
  have h := bernoulli hs s
  rw [← mul_div_assoc,mul_inv_cancel₀ (by positivity : (s:ℝ) ≠ 0)] at h
  have hr := radius_mem hs
  calc
    _ ≤ radius s ^ (s * (a / s)) := pow_le_pow_of_le_one hr.1 hr.2.le (Nat.mul_div_le _ _)
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hr.1 _) (by linarith) _

theorem low_geom {s : ℕ} (a : ℕ) : low s a ≤ (2/3:ℝ) ^ (a/s) := by
  unfold low
  split
  · rw [Nat.div_eq_of_lt (by omega),pow_zero]
  · positivity

private theorem geom_residue (s : ℕ) (m k : ℕ) :
    ∑ a ∈ (range m).filter (fun a => a % s = k), (2/3:ℝ) ^ (a/s) ≤ 3 := by
  let L := (range m).filter (fun a => a % s = k)
  have he : (∑ a ∈ L.image (· / s), (2/3:ℝ) ^ a) =
      ∑ a ∈ L, (2/3:ℝ) ^ (a/s) := by
    apply sum_image
    intro x hx y hy hxy
    have e := Nat.mod_add_div x s
    rw [(mem_filter.mp hx).2,hxy,← (mem_filter.mp hy).2,Nat.mod_add_div] at e
    exact e.symm
  rw [← he]
  have sub : L.image (· / s) ⊆ Ico 0 m := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_Ico.mpr ⟨Nat.zero_le _,lt_of_le_of_lt (Nat.div_le_self _ _)
      (mem_range.mp (mem_filter.mp hb).1)⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  exact (geom_sum_Ico_le_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).trans
    (by norm_num)

private theorem scalar_error {N : ℕ} (hN : 8 ≤ N) (i a : ℕ) :
    |radius (N^(i+1)) ^ a - low (N^(i+1)) a| ≤ 2/(N:ℝ) +
    (cutMultiplier N (i+2) a - cutMultiplier N i a) := by
  have hn : 0 < N := by omega
  have hn' : 0 < (N:ℝ) := by positivity
  have hs : 0 < N^(i+1) := by positivity
  have hr := radius_mem hs
  have hl := low_mem (N^(i+1)) a
  have hp := pow_nonneg hr.1 a
  have hq := pow_le_one₀ hr.1 hr.2.le (n := a)
  have hi : N^i ≤ N^(i+1) := Nat.pow_le_pow_right hn (by omega)
  have hj : N^(i+1) ≤ N^(i+2) := Nat.pow_le_pow_right hn (by omega)
  by_cases hu : a < N^i
  · have hh : 8*a < N^(i+1) := by
      rw [pow_succ,mul_comm (N^i)]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hu (by norm_num)) (Nat.mul_le_mul_right _ hN)
    rw [low,if_pos hh,cutMultiplier,if_pos (hu.trans_le (hi.trans hj)),cutMultiplier,if_pos hu,
      sub_self,add_zero,abs_of_nonpos (sub_nonpos.mpr hq)]
    have hb := one_add_mul_le_pow (a := radius (N^(i+1)) - 1) (by linarith [hr.1]) a
    rw [add_sub_cancel] at hb
    have hc : (N^(i+1):ℕ) = N^i * N := pow_succ _ _
    have hd : (a:ℝ) * ((N^(i+1):ℕ):ℝ)⁻¹ ≤ 1 / (N:ℝ) := by
      rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hn',one_mul]
      exact_mod_cast (show a * N ≤ N^(i+1) by rw [hc]; exact Nat.mul_le_mul_right _ hu.le)
    have he : 1 - radius (N^(i+1)) ≤ ((N^(i+1):ℕ):ℝ)⁻¹ := by
      nlinarith [radius_sq hs,hr.1,hr.2]
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) a),
      (show 1 / (N:ℝ) ≤ 2 / (N:ℝ) from div_le_div_of_nonneg_right (by norm_num) hn'.le)]
  by_cases hv : a < N^(i+2)
  · rw [cutMultiplier,if_pos hv,cutMultiplier,if_neg hu]
    exact abs_le.mpr ⟨by linarith [hl.2,(show 0 ≤ 2 / (N:ℝ) by positivity)],
      by linarith [hl.1,(show 0 ≤ 2 / (N:ℝ) by positivity)]⟩
  rw [low,if_neg (by omega),sub_zero,abs_of_nonneg hp,cutMultiplier,if_neg hv,cutMultiplier,if_neg hu,
    sub_zero,add_zero,le_div_iff₀ hn']
  have hb := bernoulli hs a
  have hc : (N:ℝ) ≤ (a:ℝ) * ((N^(i+1):ℕ):ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact_mod_cast (show N * N^(i+1) ≤ a by rw [mul_comm,← pow_succ]; exact le_of_not_gt hv)
  linarith [mul_le_mul_of_nonneg_left hc hp]

theorem sum_scalar {L : Type*} [Fintype L] {N : ℕ} (hN : 8 ≤ N) {i : L → ℕ}
    (hi : Function.Injective i) (hi' : ∀ l, i l ∈ Icc 1 N) (a : ℕ) :
    ∑ l, |radius (N^(i l)) ^ a - low (N^(i l)) a| ≤ 4 := by
  let f (k : ℕ) := |radius (N^(k+1)) ^ a - low (N^(k+1)) a|
  let g (l : L) := i l - 1
  have he (l : L) : g l + 1 = i l := Nat.sub_add_cancel (mem_Icc.mp (hi' _)).1
  have hs : univ.image g ⊆ range N := by
    intro k hk
    obtain ⟨l,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (by have := (mem_Icc.mp (hi' l)).2; rw [← he] at this; omega)
  have hf : ∑ l, |radius (N^(i l)) ^ a - low (N^(i l)) a| = ∑ k ∈ univ.image g, f k := by
    rw [sum_image]
    · simp [f,he]
    · intro l _ m _ hlm
      exact hi (by rw [← he l,hlm,he])
  rw [hf]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  apply (sum_le_sum (s := range N) fun k _ => scalar_error hN k a).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast
    (show N ≠ 0 by omega))]
  let G (k : ℕ) := cutMultiplier N k a + cutMultiplier N (k+1) a
  have eq (k : ℕ) : cutMultiplier N (k+2) a - cutMultiplier N k a = G (k+1) - G k := by
    unfold G
    ring
  simp_rw [eq]
  rw [sum_range_sub]
  unfold G
  linarith only [(step_unit N N a).2,(step_unit N (N+1) a).2,(step_unit N 0 a).1,(step_unit N 1 a).1]

def err (s t : ℕ) (x : ℕ × ℕ) :=
  radius s ^ x.1 * radius t ^ x.2 - low s x.1 * low t x.2

theorem err_l1 {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (m : ℕ) (x : ℕ × ℕ) :
    ∑ y ∈ (range m ×ˢ range m).filter
      (fun y => y.1 % s = x.1 % s ∧ y.2 % t = x.2 % t), |err s t y| ≤ 18 := by
  let G (a b : ℕ) := (2/3:ℝ)^(a/b)
  let A := (range m).filter (fun a => a % s = x.1 % s)
  let B := (range m).filter (fun b => b % t = x.2 % t)
  have he : (range m ×ˢ range m).filter
      (fun y => y.1 % s = x.1 % s ∧ y.2 % t = x.2 % t) = A ×ˢ B := by
    ext y
    simp only [A,B,mem_filter,mem_product]
    tauto
  rw [he]
  calc
    _ ≤ ∑ y ∈ A ×ˢ B, 2 * (G y.1 s * G y.2 t) := by
      apply sum_le_sum
      intro y _
      have h := mul_le_mul (radius_geom hs y.1) (radius_geom ht y.2)
        (pow_nonneg (radius_mem ht).1 _) (by positivity)
      have k := mul_le_mul (low_geom (s := s) y.1) (low_geom (s := t) y.2)
        (low_mem t _).1 (by positivity)
      rw [err]
      have hA := mul_nonneg (pow_nonneg (radius_mem hs).1 y.1) (pow_nonneg (radius_mem ht).1 y.2)
      have hB := mul_nonneg (low_mem s y.1).1 (low_mem t y.2).1
      unfold G
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ 18 := by
      rw [← mul_sum,sum_product]
      simp_rw [← mul_sum,← sum_mul]
      have h := mul_le_mul (geom_residue s m (x.1 % s)) (geom_residue t m (x.2 % t))
        (sum_nonneg (fun _ _ => by positivity)) (by norm_num)
      unfold A B G
      linarith

theorem err_scales {L : Type*} [Fintype L] {N : ℕ} (hN : 8 ≤ N) {i j : L → ℕ}
    (hi : Function.Injective i) (hi' : ∀ l, i l ∈ Icc 1 N)
    (hj : Function.Injective j) (hj' : ∀ l, j l ∈ Icc 1 N) (x : ℕ × ℕ) :
    ∑ l, |err (N^(i l)) (N^(j l)) x| ≤ 8 := by
  have hn : 0 < N := by omega
  calc
    _ ≤ ∑ l, (|radius (N^(i l)) ^ x.1 - low (N^(i l)) x.1| +
        |radius (N^(j l)) ^ x.2 - low (N^(j l)) x.2|) := by
      apply sum_le_sum
      intro l _
      have h := radius_mem (s := N^(j l)) (by positivity)
      have k := low_mem (N^(i l)) x.1
      unfold err
      rw [show ∀ a b c d : ℝ, a*b-c*d = (a-c)*b+c*(b-d) by intros; ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg h.1 _),abs_of_nonneg k.1]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h.1 h.2.le))
        (mul_le_of_le_one_left (abs_nonneg _) k.2)
    _ ≤ 8 := by
      rw [sum_add_distrib]
      linarith [sum_scalar hN hi hi' x.1,sum_scalar hN hj hj' x.2]

end Bidisc.Sampling
end

/-! ## DiscreteSamples -/

noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def sample {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (k : ℕ × ℕ) : Bidisk :=
  ⟨((radius s:ℂ) * fourier 1 (center s k.1),(radius t:ℂ) * fourier 1 (center t k.2)),by
    constructor
    · simpa [norm_mul,Complex.norm_real,Real.norm_of_nonneg (radius_mem hs).1] using (radius_mem hs).2
    · simpa [norm_mul,Complex.norm_real,Real.norm_of_nonneg (radius_mem ht).1] using (radius_mem ht).2⟩

def freq (x : ℕ × ℕ) : ℤ × ℤ := (x.1,x.2)

theorem freq_inj : Function.Injective freq := by
  intro x y he
  exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst he : (x.1:ℤ) = y.1))
    (Int.ofNat_inj.mp (congrArg Prod.snd he : (x.2:ℤ) = y.2))

private theorem fourier_pow (z : UnitAddCircle) (n : ℕ) :
    fourier 1 z ^ n = fourier (n:ℤ) z := by
  induction n with
  | zero => rw [Nat.cast_zero,pow_zero,fourier_zero]
  | succ n ih => rw [Nat.cast_succ,pow_succ,ih,fourier_add]

def partialSum (s t m : ℕ) (c : ℕ → ℕ → ℂ) (k : ℕ × ℕ) : ℂ :=
  ∑ x ∈ grid m m, ((low s x.1 * low t x.2 : ℝ):ℂ) * c x.1 x.2 * wave s t k (freq x)

theorem remainder_eq {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (m : ℕ) (c : ℕ → ℕ → ℂ)
    (k : ℕ × ℕ) :
    evalTwo (polynomial m c) (sample hs ht k) - partialSum s t m c k =
    ∑ x ∈ grid m m, (err s t x:ℂ) * c x.1 x.2 * wave s t k (freq x) := by
  rw [eventually_top.mp (disk_reads.poly m c)]
  simp only [pointCoord,sample,if_true,Bool.false_eq_true,if_false,series,mul_pow,fourier_pow,
    partialSum,grid,sum_product,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [err,freq,wave,mode,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow]
  ring

theorem remainder_bound {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (m : ℕ) (c : ℕ → ℕ → ℂ) :
    ((s:ℝ)*t)⁻¹ * ∑ k ∈ grid s t,
      ‖evalTwo (polynomial m c) (sample hs ht k) - partialSum s t m c k‖^2 ≤
    18 * ∑ x ∈ grid m m, |err s t x| * ‖c x.1 x.2‖^2 := by
  simp_rw [remainder_eq]
  have h := grid_bound (grid m m) hs ht (fun x => (err s t x : ℂ)) (fun x => c x.1 x.2) freq
    (fun x y => y.1 % s = x.1 % s ∧ y.2 % t = x.2 % t)
    (fun _ _ h => ⟨h.1.symm,h.2.symm⟩)
    (fun _ _ _ _ h₁ h₂ => ⟨Nat.modEq_iff_dvd.mpr h₁,Nat.modEq_iff_dvd.mpr h₂⟩)
    18 (fun x _ => by simpa only [Complex.norm_real,Real.norm_eq_abs,grid] using err_l1 hs ht m x)
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h

theorem remainder_scales {L : Type*} [Fintype L] {N : ℕ} (hN : 8 ≤ N) {i j : L → ℕ}
    (hi : Function.Injective i) (hi' : ∀ l, i l ∈ Icc 1 N)
    (hj : Function.Injective j) (hj' : ∀ l, j l ∈ Icc 1 N)
    (m : ℕ) (c : ℕ → ℕ → ℂ) :
    ∑ l, (((N^(i l):ℕ):ℝ)*((N^(j l):ℕ):ℝ))⁻¹ * ∑ k ∈ grid (N^(i l)) (N^(j l)),
      ‖evalTwo (polynomial m c) (sample (s := N^(i l)) (t := N^(j l))
        (pow_pos (by omega) _) (pow_pos (by omega) _) k) - partialSum (N^(i l)) (N^(j l)) m c k‖^2 ≤
    144 * mass m c := by
  have hn : 0 < N := by omega
  apply (sum_le_sum (s := univ) (fun l _ =>
    remainder_bound (pow_pos hn (i l)) (pow_pos hn (j l)) m c)).trans
  rw [← mul_sum,sum_comm]
  have he : mass m c = ∑ x ∈ grid m m, ‖c x.1 x.2‖^2 := by rw [mass,grid,sum_product]
  rw [he,mul_sum,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_mul]
  linarith [mul_le_mul_of_nonneg_right (err_scales hN hi hi' hj hj' x)
    (sq_nonneg ‖c x.1 x.2‖)]

end Bidisc.Sampling
end

/-! ## Quadrature -/

noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def cutoff (s t : ℕ) (x : ℤ × ℤ) := 8*x.1 < (s:ℤ) ∧ 8*x.2 < (t:ℤ)
instance (s t : ℕ) : DecidablePred (cutoff s t) := fun x => by unfold cutoff; infer_instance

def shifted (s t : ℕ) (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ) := if cutoff s t x then f x else 0

def square (m : ℕ) := (grid m m).image freq

def extend (m : ℕ) (c : ℕ → ℕ → ℂ) (x : ℤ × ℤ) :=
  if x ∈ square m then c x.1.toNat x.2.toNat else 0

theorem square_nonneg {m : ℕ} (x : ℤ × ℤ) (hx : x ∈ square m) : 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  simp [freq]

theorem extend_zero (m : ℕ) (c : ℕ → ℕ → ℂ) (x : ℤ × ℤ) (hx : x ∉ square m) :
    extend m c x = 0 := if_neg hx

theorem extend_freq (m : ℕ) (c : ℕ → ℕ → ℂ) (x : ℕ × ℕ) (hx : x ∈ grid m m) :
    extend m c (freq x) = c x.1 x.2 := by
  rw [extend,if_pos (show freq x ∈ square m from mem_image_of_mem freq hx)]
  simp [freq]

theorem extend_mass (m : ℕ) (c : ℕ → ℕ → ℂ) :
    ∑ x ∈ square m, ‖extend m c x‖^2 = mass m c := by
  rw [square,sum_image freq_inj.injOn]
  calc
    _ = ∑ x ∈ grid m m, ‖c x.1 x.2‖^2 :=
      sum_congr rfl fun x hx => by rw [extend_freq m c x hx]
    _ = _ := by rw [grid,sum_product,mass]

theorem expand_partial (s t m : ℕ) (c : ℕ → ℕ → ℂ) (k : ℕ × ℕ) :
    partialSum s t m c k =
    ∑ x ∈ (square m).filter (cutoff s t), extend m c x * wave s t k x := by
  rw [sum_filter,square,sum_image freq_inj.injOn,partialSum]
  apply sum_congr rfl
  intro x hx
  rw [extend_freq m c x hx]
  have h : cutoff s t (freq x) ↔ 8*x.1 < s ∧ 8*x.2 < t := by
    unfold cutoff freq
    dsimp
    omega
  rw [if_congr h rfl rfl]
  by_cases ha : 8*x.1 < s <;> by_cases hb : 8*x.2 < t <;> simp [low,ha,hb]

variable {A : Type*} (Φ : A → ℤ × ℤ)

def convolution (D : Finset A) (w : A → ℂ) (s t : ℕ) (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ) :=
  ∑ d ∈ D, w d * shifted s t f (x - Φ d)

def multiplier (D : Finset A) (w : A → ℂ) (s t : ℕ) (k : ℕ × ℕ) :=
  ∑ d ∈ D, w d * wave s t k (Φ d)

def spectrum (D : Finset A) (s t m : ℕ) := D.biUnion fun d =>
  ((square m).filter (cutoff s t)).image (fun x => x + Φ d)

theorem spectrum_width {D : Finset A} {s t : ℕ} (m : ℕ)
    (hD : ∀ d ∈ D, 16*|(Φ d).1| < (s:ℤ) ∧ 16*|(Φ d).2| < (t:ℤ)) :
    ∀ x ∈ spectrum Φ D s t m, 2 * |x.1| < (s:ℤ) ∧ 2 * |x.2| < (t:ℤ) := by
  intro x hx
  obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hb⟩ := hD d hd
  obtain ⟨hc,he⟩ := mem_filter.mp hy
  have hn := square_nonneg _ hc
  unfold cutoff at he
  rw [Prod.fst_add,Prod.snd_add]
  constructor
  · linarith [abs_add_le y.1 (Φ d).1,abs_of_nonneg hn.1,he.1]
  · linarith [abs_add_le y.2 (Φ d).2,abs_of_nonneg hn.2,he.2]

theorem convolution_expand (D : Finset A) (w : A → ℂ) (s t m : ℕ) (c : ℕ → ℕ → ℂ)
    (k : ℕ × ℕ) :
    multiplier Φ D w s t k * partialSum s t m c k =
      ∑ x ∈ spectrum Φ D s t m, convolution Φ D w s t (extend m c) x * wave s t k x := by
  rw [multiplier,expand_partial,sum_mul]
  simp only [convolution,sum_mul]
  rw [sum_comm (s := spectrum Φ D s t m)]
  apply sum_congr rfl
  intro d hd
  let T := ((square m).filter (cutoff s t)).image (fun x => x + Φ d)
  have ht : T ⊆ spectrum Φ D s t m := fun x hx => mem_biUnion.mpr ⟨d,hd,hx⟩
  rw [← sum_subset ht]
  · rw [mul_sum]
    unfold T
    rw [sum_image (fun _ _ _ _ h => add_right_cancel h)]
    apply sum_congr rfl
    intro x hx
    rw [add_sub_cancel_right,shifted,if_pos (mem_filter.mp hx).2]
    simp only [wave,mode_add]
    ring
  · intro x _ hx
    have h : shifted s t (extend m c) (x-Φ d) = 0 := by
      unfold shifted
      split
      · rename_i h
        apply extend_zero
        intro he
        exact hx (mem_image.mpr ⟨_,mem_filter.mpr ⟨he,h⟩,sub_add_cancel _ _⟩)
      · rfl
    rw [h,mul_zero,zero_mul]

private theorem scalar_square (z p w : ℂ) (hw : 1/4 ≤ ‖w‖) :
    ‖z‖^2 ≤ 32 * ‖w*p‖^2 + 2 * ‖z-p‖^2 := by
  have ha : ‖z‖ ≤ ‖p‖ + ‖z-p‖ := by
    simpa [add_sub_cancel] using norm_add_le p (z-p)
  have hb : ‖p‖ ≤ 4 * ‖w*p‖ := by
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_right hw (norm_nonneg p)]
  nlinarith [sq_nonneg (4*‖w*p‖-‖z-p‖),norm_nonneg z,norm_nonneg (z-p),
    norm_nonneg (w*p)]

theorem one_leaf {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (m : ℕ) (c : ℕ → ℕ → ℂ)
    {D : Finset A} {w : A → ℂ} {E : Finset (ℕ × ℕ)} {T : Finset (ℤ × ℤ)}
    (hD : ∀ d ∈ D, 16*|(Φ d).1| < (s:ℤ) ∧ 16*|(Φ d).2| < (t:ℤ))
    (hT : spectrum Φ D s t m ⊆ T)
    (hE : E ⊆ grid s t)
    (hw : ∀ k ∈ E, 1/4 ≤ ‖multiplier Φ D w s t k‖) :
    ((s:ℝ)*t)⁻¹ * ∑ k ∈ E, ‖evalTwo (polynomial m c) (sample hs ht k)‖^2 ≤
      32 * (∑ x ∈ T, ‖convolution Φ D w s t (extend m c) x‖^2) +
      2 * (((s:ℝ)*t)⁻¹ * ∑ k ∈ grid s t,
        ‖evalTwo (polynomial m c) (sample hs ht k) - partialSum s t m c k‖^2) := by
  have hq : ((s:ℝ)*t)⁻¹ * ∑ k ∈ grid s t,
      ‖multiplier Φ D w s t k * partialSum s t m c k‖^2 ≤
      ∑ x ∈ T, ‖convolution Φ D w s t (extend m c) x‖^2 := by
    simp_rw [convolution_expand]
    exact (grid_quadrature _ hs ht _ (spectrum_width Φ m hD)).trans
      (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity))
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := E) fun k hk =>
    scalar_square (evalTwo (polynomial m c) (sample hs ht k)) (partialSum s t m c k) _
      (hw k hk)) (by positivity : 0 ≤ ((s:ℝ)*t)⁻¹)).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE
    (fun _ _ _ => by positivity)) (by positivity : 0 ≤ ((s:ℝ)*t)⁻¹)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hq]

end Bidisc.Sampling
end

/-! ## Sampling -/

noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

open Bidisc.Radial

theorem radial_transfer {P : (Bidisk → ℂ) → ℝ} (hP : Continuous P)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ F : H2, P (evalTwo F) ≤ C * ‖F‖^2)
    {g : ℂ × ℂ → ℂ} {A : ℝ} (hg : Bound 2 g A) :
    P (inside g) ≤ C * A^2 := by
  obtain ⟨r,_,hr,lim⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 by norm_num)
  choose v hval hev using fun n => slice_lift hg.1 (hr n)
  have hn (n : ℕ) : ‖v n‖^2 ≤ A^2 := by
    rw [norm_sq_T]
    refine le_trans (le_of_eq ?_) (hg.2.2 _ (hr n))
    apply integral_congr_ae
    filter_upwards [hval n] with x he
    rw [he]
  have he : Tendsto (fun n => evalTwo (v n)) atTop (𝓝 (inside g)) := by
    apply tendsto_pi_nhds.mpr
    intro p
    simp_rw [hev]
    have L : Tendsto (fun n => ((r n:ℂ)*p.val.1,(r n:ℂ)*p.val.2)) atTop (𝓝 p.val) := by
      have l := Complex.continuous_ofReal.continuousAt.tendsto.comp lim
      simpa [Function.comp_def] using (l.mul_const p.val.1).prodMk_nhds (l.mul_const p.val.2)
    exact (hg.1.continuousOn p.val p.property).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨L,
        (Eventually.of_forall (fun n => ⟨scaled_lt (hr n).1.le (hr n).2 p.property.1.le,
          scaled_lt (hr n).1.le (hr n).2 p.property.2.le⟩))⟩)
  exact le_of_tendsto ((hP.tendsto _).comp he) (Eventually.of_forall fun n =>
    (h _).trans (mul_le_mul_of_nonneg_left (hn n) hC))

theorem polynomial_transfer {P : (Bidisk → ℂ) → ℝ} (hP : Continuous P)
    {C : ℝ} (h : ∀ m c, P (evalTwo (polynomial m c)) ≤ C * mass m c) :
    ∀ F : H2, P (evalTwo F) ≤ C * ‖F‖^2 := by
  have he : Continuous evalTwo := continuous_pi fun p => (functional p).continuous
  intro F
  apply (isClosed_le (hP.comp he) (continuous_const.mul (continuous_id.norm.pow 2)) : IsClosed
    {x : H2 | P (evalTwo x) ≤ C * ‖x‖^2}).closure_subset_iff.mpr _ (finite_dense F)
  intro x hx
  change ∀ᶠ m : ℕ in atTop, ∃ c, x = polynomial m c at hx
  obtain ⟨m,c,rfl⟩ := hx.exists
  change P (evalTwo (polynomial m c)) ≤ C * ‖polynomial m c‖^2
  rw [show ‖polynomial m c‖^2 = mass m c from poly_norm _ _ _ actual_axes _ _ _]
  exact h _ _

variable {A U : Type*} {N : ℕ}
    (L : Finset U) (i j : U → ℕ) (E : U → Finset (ℕ × ℕ))

def samplingEnergy (hN : 0 < N) (F : Bidisk → ℂ) :=
  ∑ l ∈ L, (((N^(i l):ℕ):ℝ)*((N^(j l):ℕ):ℝ))⁻¹ *
    ∑ k ∈ E l, ‖F (sample (pow_pos hN (i l)) (pow_pos hN (j l)) k)‖^2

theorem sampling_continuous (hN : 0 < N) : Continuous (samplingEnergy L i j E hN) := by
  unfold samplingEnergy
  fun_prop

variable (Φ : A → ℤ × ℤ) (D : U → Finset A) (w : U → A → ℂ)

def CoefficientBound (N : ℕ) (C : ℝ) : Prop :=
  ∀ (S T : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℂ), (∀ x ∈ S, 0 ≤ x.1 ∧ 0 ≤ x.2) →
    (∀ x ∉ S, f x = 0) →
      ∑ l ∈ L, ∑ x ∈ T, ‖convolution Φ (D l) (w l) (N^(i l)) (N^(j l)) f x‖^2 ≤
        C * ∑ x ∈ S, ‖f x‖^2

theorem sampling_bound {C : ℝ} (hN : 8 ≤ N)
    (hi : Set.InjOn i (↑L : Set U)) (hi' : ∀ l ∈ L, i l ∈ Icc 1 N)
    (hj : Set.InjOn j (↑L : Set U)) (hj' : ∀ l ∈ L, j l ∈ Icc 1 N)
    (hD : ∀ l ∈ L, ∀ d ∈ D l, 16*|(Φ d).1| < ((N^(i l):ℕ):ℤ) ∧
        16*|(Φ d).2| < ((N^(j l):ℕ):ℤ))
    (hE : ∀ l ∈ L, E l ⊆ grid (N^(i l)) (N^(j l)))
    (hw : ∀ l ∈ L, ∀ k ∈ E l, 1/4 ≤ ‖multiplier Φ (D l) (w l) (N^(i l)) (N^(j l)) k‖)
    (hc : CoefficientBound L i j Φ D w N C) :
    ∀ F : H2, samplingEnergy L i j E (show 0 < N by omega) (evalTwo F) ≤
      (32*C+288)*‖F‖^2 := by
  apply polynomial_transfer (sampling_continuous _ _ _ _ _)
  intro m c
  let T := L.biUnion fun l => spectrum Φ (D l) (N^(i l)) (N^(j l)) m
  have he := hc (square m) T (extend m c) square_nonneg (extend_zero m c)
  rw [extend_mass] at he
  have hr := remainder_scales hN (i := fun l : L => i l.val) (j := fun l : L => j l.val)
    hi.injective (fun l => hi' _ l.property) hj.injective (fun l => hj' _ l.property) m c
  rw [sum_coe_sort L (fun l =>
    (((N^(i l):ℕ):ℝ)*((N^(j l):ℕ):ℝ))⁻¹ * ∑ k ∈ grid (N^(i l)) (N^(j l)),
      ‖evalTwo (polynomial m c) (sample (s := N^(i l)) (t := N^(j l))
        (pow_pos (by omega) _) (pow_pos (by omega) _) k) - partialSum (N^(i l)) (N^(j l)) m c k‖^2)] at hr
  have hn : 0 < N := by omega
  unfold samplingEnergy
  apply (sum_le_sum (s := L) (fun l hl =>
    one_leaf Φ (pow_pos hn _) (pow_pos hn _) m c (hD l hl)
      (show spectrum Φ (D l) (N^(i l)) (N^(j l)) m ⊆ T from
        fun _ h => mem_biUnion.mpr ⟨l,hl,h⟩) (hE l hl) (hw l hl))).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [he,hr]

end Bidisc.Sampling
end

/-! ## TreeTransfer -/

/-!
# Direct transfer of the weighted square estimate

We use the ordered estimate from Section 5 with one digit per vertex.
Write Φa for the sum of the signed frequency vectors times these digits.
For each c in ℤ² we read the coefficients of f at c + Φa on a box of radius r+D.
Center the two coordinates separately at their minima on the support. The
resulting ordered labels have constant sum and are positive in both orders.

* `center` compares the rectangular and ordered projections. When they
  differ, one coordinate of every retained frequency lies between 1/16
  and 1/8 of its leaf scale. Each frequency belongs to at most two such
  strips, giving 128 + 2 in `local_all`.
* `reindex` recovers the Fourier coefficients of the product on the
  inner box of radius r. The margin D covers the support of the weight.
  Bessel's inequality and 0 ≤ W ≤ 1 give `local_square`.
* `transfer` sums over c. Taking r = 2 |V| D bounds the ratio of box
  cardinalities by two, hence the constant 260.

`coefficients` applies these estimates to the leaves p ++ [false] with
p of length n. This route bypasses the intermediate Hankel form.
-/
noncomputable section
namespace Quilt.Transfer
open Finset Ordered Bidisc.Weights Bidisc.Sampling
open scoped Classical ComplexConjugate

variable {n N R k : ℕ}

theorem ordered_grid (P : Weight) (L : Finset Ordered.Path)
    (hL : ∀ l ∈ L, l.length = n) (hk : 2*R + P.D < k) :
    OrderedBound (μ n k) (fun u (z : X n k) => P.W u (Bidisc.Weights.grid z)) χ L R := by
  intro s hs α β hα hβ hγ he F
  have ho : Ortho (μ n k) (χ (n:=n) (k:=k)) R :=
    Bidisc.Weights.orthogonal (by omega)
  refine ordered n s α β L _ _ _ hL (μ_nonneg _ _) (fun u _ z => P.bounds_W u _)
    ?_ ?_ hα hβ hγ F
  · intro t ht f
    exact (parseval (μ n k) χ t f (fun a ha b hb => ho _ (hs (ht ha)) _ (hs (ht hb)))).le
  intro u v hv huv a ha b hb h
  exact P.compression_grid hk 0 u v hv huv a (hs ha) b (hs hb)
    (fun z hz h' h'' => congrArg (fun r : ℤ => r - 0) (he a ha b hb z (h z hz h' h'')))

theorem transferred (P : Weight) (L : Finset Ordered.Path)
    (hL : ∀ l ∈ L, l.length = n) (hl : Large n (radius n P.D+P.D) N)
    (S T : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℂ) (hS : ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hf : ∀ p ∉ S, f p = 0) :
    ∑ l ∈ L, ∑ p ∈ T, ‖conv N (P.sup n) P.coeff f l p‖^2 ≤
      260 * ∑ p ∈ S, ‖f p‖^2 := by
  let k := 2*(radius n P.D+P.D)+P.D+1
  have hk : 2*(radius n P.D+P.D)+P.D < k := by unfold k; omega
  exact transfer hl le_rfl hL (μ_nonneg n k)
    (Bidisc.Weights.orthogonal (by omega)) (fun l _ _ => P.bounds_W l _)
    (fun l _ a ha => (P.sup_spec l a ha).1) (fun l _ => P.coeff_zero l)
    (fun l _ => P.moment_grid hk l) (ordered_grid P L hL hk) S T f hS hf

theorem coefficients (P : Weight) (n : ℕ) :
    ∀ᶠ N in Filter.atTop,
      CoefficientBound (univ : Finset ↥(paths n)) (fun p => leaf n p.val false)
        (fun p => leaf n p.val true) (Φ (n:=n+1) N)
        (fun p => P.sup (n+1) (p.val ++ [false])) (fun p => P.coeff (p.val ++ [false])) N 260 ∧
      ∀ p : ↥(paths n), ∀ d ∈ P.sup (n+1) (p.val ++ [false]),
        16 * |(Φ N d).1| < ((N^(leaf n p.val false):ℕ):ℤ) ∧
        16 * |(Φ N d).2| < ((N^(leaf n p.val true):ℕ):ℤ) := by
  filter_upwards [eventually_large (n+1) (radius (n+1) P.D + P.D)] with N hN
  let j (p : ↥(paths n)) := p.val ++ [false]
  have hj : Function.Injective j :=
    fun _ _ he => Subtype.ext (List.append_cancel_right he)
  have hjl (p : ↥(paths n)) : (j p).length = n+1 := by
    simp [j, mem_paths.mp p.property]
  constructor
  · intro S T f hs hf
    let L := univ.image j
    have hL : ∀ l ∈ L, l.length = n+1 := by
      intro l hl
      obtain ⟨p,_,rfl⟩ := mem_image.mp hl
      exact hjl p
    have ht := transferred P L hL hN S T f hs hf
    unfold L at ht
    rw [sum_image hj.injOn] at ht
    refine le_trans (le_of_eq ?_) ht
    simp only [convolution, Bidisc.Sampling.shifted, cutoff, Nat.cast_pow, conv, rect, leaf, x, y, j]
  intro p d hd
  obtain ⟨ha,hb⟩ := P.sup_spec _ d hd
  have h := spectrum hN (hjl p).le d (B_mono (Nat.le_add_left _ _) ha) hb
  simpa only [Nat.cast_pow, j, leaf, x, y] using h

end Quilt.Transfer
end

/-! ## TreeSampling -/

noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

open Quilt Quilt.Transfer Bidisc.Weights Bidisc.Radial

abbrev treeEnergy (n : ℕ) {N : ℕ} (hN : 0 < N) (E : ↥(paths n) → Finset (ℕ × ℕ)) :=
  samplingEnergy univ (fun p : ↥(paths n) => leaf n p.val false)
    (fun p => leaf n p.val true) E hN

def TreeBound (n : ℕ) {N : ℕ} (hN : 0 < N) (E : ↥(paths n) → Finset (ℕ × ℕ)) : Prop :=
  (∀ F : H2, treeEnergy n hN E (evalTwo F) ≤ 8608 * ‖F‖^2) ∧
  (∀ (g : ℂ × ℂ → ℂ) (A : ℝ), Bound 2 g A → treeEnergy n hN E (inside g) ≤ 8608 * A^2)

def StrongOn (P : Weight) (n N : ℕ) (E : ↥(paths n) → Finset (ℕ × ℕ)) : Prop :=
  ∀ p : ↥(paths n), ∀ k ∈ E p, 1/4 ≤ P.W (p.val ++ [false])
    (Weight.phases (n+1) N (center (N^(leaf n p.val false)) k.1)
      (center (N^(leaf n p.val true)) k.2))

theorem tree_sample (P : Weight) (n N : ℕ) (hN : 8 ≤ N) (hn : Quilt.size (n+1) ≤ N)
    (hc : CoefficientBound (univ : Finset ↥(paths n)) (fun p => leaf n p.val false)
      (fun p => leaf n p.val true) (Φ (n:=n+1) N) (fun p => P.sup (n+1) (p.val ++ [false]))
      (fun p => P.coeff (p.val ++ [false])) N 260)
    (hD : ∀ p : ↥(paths n), ∀ d ∈ P.sup (n+1) (p.val ++ [false]),
      16 * |(Φ N d).1| < ((N^(leaf n p.val false):ℕ):ℤ) ∧
      16 * |(Φ N d).2| < ((N^(leaf n p.val true):ℕ):ℤ))
    (E : ↥(paths n) → Finset (ℕ × ℕ))
    (hE : ∀ p, E p ⊆ grid (N^(leaf n p.val false)) (N^(leaf n p.val true)))
    (hw : StrongOn P n N E) :
    TreeBound n (show 0 < N by omega) E := by
  have hi (d : Bool) : Set.InjOn (fun p : ↥(paths n) => leaf n p.val d)
      (↑(univ : Finset ↥(paths n)) : Set ↥(paths n)) := by
    intro p _ q _ h
    exact Subtype.ext (leaf_injective (mem_paths.mp p.property) (mem_paths.mp q.property) d h)
  have he (d : Bool) (p : ↥(paths n)) : leaf n p.val d ∈ Icc 1 N := by
    have hp := mem_paths.mp p.property
    exact mem_Icc.mpr ⟨rank_pos d (a := p.val ++ [false]) (n := n+1)
      (by simp [hp]) (by simp),(leaf_lt hp d).le.trans hn⟩
  have ha := sampling_bound _ _ _ E _ _ _ hN (hi false) (fun p _ => he false p)
    (hi true) (fun p _ => he true p) (fun p _ => hD p) (fun p _ => hE p)
    (fun p _ k hk => ?_) hc
  · norm_num only at ha
    exact ⟨ha,fun g A hg => radial_transfer (sampling_continuous _ _ _ _ _) (by norm_num) ha hg⟩
  · simp only [multiplier,wave,mode,← P.expand_pull]
    exact (hw p k hk).trans (by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _)

end Bidisc.Sampling
end

/-! ## DigitGate -/

/-! The leading digit in a block of length N, for q dividing N.
The congruence in Section 4.1 is imposed by shifting the difference by q/4. -/
namespace Quilt
noncomputable section

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

theorem uniform_equiv (e : B ≃ A) (f : A → ℝ) :
    (uniform B).mean (fun b => f (e b)) = (uniform A).mean f := by
  rw [uniform_formula,uniform_formula,Fintype.card_congr e,Equiv.sum_comp e]

def Gate.pullback (G : Gate A) (e : B ≃ A) : Gate B where
  hit a b := G.hit (e a) (e b)
  indicator _ _ := G.indicator _ _
  col b := (uniform_equiv e (fun a => G.hit a (e b))).trans (G.col _)
  row a := (uniform_equiv e (G.hit (e a))).trans (G.row _)

variable {N q : ℕ} [NeZero N] [NeZero q]

def splitDigit (hd : q ∣ N) : Fin N ≃ ZMod q × Fin (N/q) :=
  ((finCongr (Nat.mul_div_cancel' hd).symm).trans finProdFinEquiv.symm).trans
    (Equiv.prodCongr (ZMod.finEquiv q).toEquiv (Equiv.refl _))

omit [NeZero N] in
theorem splitDigit_fst (hd : q ∣ N) (a : Fin N) :
    (splitDigit hd a).1 = (↑(a.val / (N/q)) : ZMod q) := by
  rw [← ZMod.natCast_zmod_val (splitDigit hd a).1]
  congr 1
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => rfl

def digitGate (hq : q/2*2 = q) (hd : q ∣ N) : Gate (Fin N) := by
  haveI : NeZero (N/q) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hd)
    (NeZero.pos _)).ne'⟩
  exact ((cyclic hq).extend (Fin (N/q))).pullback (splitDigit hd)

theorem digitGate_hit (hq : q/2*2 = q) (hd : q ∣ N) (a b : Fin N) :
    (digitGate hq hd).hit a b =
    if (↑(a.val / (N/q)) - ↑(b.val / (N/q)) + (↑(q/4) : ZMod q)).val < q/2 then 1 else 0 := by
  rw [← splitDigit_fst hd a,← splitDigit_fst hd b]
  rfl

end
end Quilt

/-! ## WeightLower -/

noncomputable section
namespace Bidisc.Weights
open Quilt Quilt.Ordered Finset AddCircle UnitAddTorus Bidisc.Sampling
open scoped Classical

variable {N q n L : ℕ}

theorem Weight.lower (P : Weight) (u : Path) (hu : u.length = n+1)
    (z : UnitAddTorus (Vertex (n+1)))
    (hz : ∀ v ∈ anc (n+1) u, v.val ≠ [] → 1/2 ≤ (P.p (z v))^n) :
    1/4 ≤ P.W u z := by
  let root : Vertex (n+1) := ⟨[],by simp⟩
  have hr : root ∈ anc (n+1) u := by
    refine mem_anc.mpr ⟨List.nil_prefix,fun e => ?_⟩
    change [] = u at e
    simp [← e] at hu
  let s := (anc (n+1) u).erase root
  have hs : s.card = n := by
    rw [show s = _ from rfl,card_erase_of_mem hr,anc_card u (by omega),hu]
    omega
  have hw : P.W u z = 1/2 * ∏ v ∈ s, P.p (z v) := by
    unfold W
    rw [← prod_subset (subset_univ (anc (n+1) u))
      (by intro v _ hv; rw [Weight.factor,if_neg hv]),
      ← mul_prod_erase _ _ hr]
    congr 1
    · rw [Weight.factor,if_pos hr,if_pos (show root.val = [] from rfl)]
    apply prod_congr rfl
    intro v hv
    have hh := mem_erase.mp hv
    rw [Weight.factor,if_pos hh.2,if_neg (show v.val ≠ [] from fun h => hh.1 (Subtype.ext h))]
  rw [hw]
  suffices 1/2 ≤ ∏ v ∈ s, P.p (z v) by linarith
  by_cases hn : n=0
  · have := card_eq_zero.mp (hs.trans hn)
    rw [this,prod_empty]
    norm_num
  apply (pow_le_pow_iff_left₀ (by norm_num) (prod_nonneg fun _ _ => (P.bounds _).1) hn).mp
  rw [← prod_pow,← show (∏ _v ∈ s, (1/2:ℝ)) = (1/2:ℝ)^n by rw [prod_const,hs]]
  apply prod_le_prod (by intros; norm_num)
  intro v hv
  obtain ⟨hnr,hv⟩ := mem_erase.mp hv
  exact hz v hv (fun h => hnr (Subtype.ext h))

private def midpoint (w : ℕ → Fin N) (k : ℕ) : ℝ :=
  ((code (Equiv.refl _) w k : ℝ) + 1/2) / ((N^k:ℕ) : ℝ)

private theorem floor_midpoint (w : ℕ → Fin N) {i k : ℕ} (hi : i ≤ k) :
    ⌊(N:ℝ)^i * midpoint w k⌋ = code (Equiv.refl _) w i := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (w 0).isLt
  have H := code_interval (Equiv.refl _) w hi
  let c := code (Equiv.refl (Fin N)) w
  have hl : (c i:ℝ) * (N:ℝ)^(k-i) ≤ c k := by exact_mod_cast H.1
  have hu : (c k:ℝ) + 1 ≤ ((c i:ℝ)+1) * (N:ℝ)^(k-i) := by
    exact_mod_cast (show c k + 1 ≤ (c i + 1) * N^(k-i) from H.2)
  have he : (N:ℝ)^i * midpoint w k = ((c k:ℝ)+1/2) / (N:ℝ)^(k-i) := by
    change (N:ℝ)^i * (((c k:ℝ)+1/2) / ((N^k:ℕ) : ℝ)) = _
    rw [Nat.cast_pow,show (N:ℝ)^k = (N:ℝ)^i * (N:ℝ)^(k-i) from
      by rw [← pow_add,Nat.add_sub_of_le hi]]
    field_simp; ring
  rw [he,Int.floor_eq_iff,Int.cast_natCast]
  change (c i:ℝ) ≤ _ ∧ _ < (c i:ℝ) + 1
  rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

private theorem floor_block [NeZero q] (hd : q ∣ N) (w : ℕ → Fin N) {i k : ℕ} (hi : i < k) :
    ⌊(q:ℝ) * Int.fract ((N:ℝ)^i * midpoint w k)⌋ = ((w i).val / (N/q) : ℕ) := by
  have hN := Nat.zero_lt_of_lt (w 0).isLt
  have hs := Nat.div_pos (Nat.le_of_dvd hN hd) (NeZero.pos q)
  let t := (N:ℝ)^i * midpoint w k
  have hh : ⌊(N:ℝ) * t⌋ = (N:ℤ)*⌊t⌋ + (w i).val := by
    unfold t
    rw [← mul_assoc, ← pow_succ', floor_midpoint w hi, floor_midpoint w hi.le,code]
    simp
  have hdigit : ⌊(N:ℝ) * Int.fract t⌋ = (w i).val := by
    rw [Int.floor_eq_iff,Int.cast_natCast,Int.fract,mul_sub]
    rw [Int.floor_eq_iff,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at hh
    constructor <;> linarith
  rw [Int.floor_eq_iff,Int.cast_natCast] at hdigit ⊢
  let d := (w i).val / (N/q)
  have hl : (d:ℝ)*((N/q:ℕ):ℝ) ≤ (w i).val := by exact_mod_cast Nat.div_mul_le_self (w i).val (N/q)
  have hu : ((w i).val:ℝ)+1 ≤ ((d:ℝ)+1)*((N/q:ℕ):ℝ) := by
    exact_mod_cast (show (w i).val + 1 ≤ (d+1)*(N/q) from
      (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _))
  have he : (N:ℝ) = (q:ℝ)*((N/q:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
  have hs' : 0 < ((N/q:ℕ):ℝ) := by exact_mod_cast hs
  rw [he,mul_right_comm] at hdigit
  exact ⟨(mul_le_mul_iff_of_pos_right hs').mp (hl.trans hdigit.1),
    (mul_lt_mul_iff_of_pos_right hs').mp (hdigit.2.trans_le hu)⟩

/-- The selected samples lie on branches where the polynomial weight is at
least a quarter. This statement includes the arithmetic of the cell centers. -/
theorem Weight.lower_at_index [NeZero N] [NeZero q] (P : Weight)
    (hP : ∀ t, ‖t‖ ≤ 1/4 + 1/(q:ℝ) → 1/2 ≤ (P.p t)^n)
    (hq : 4 ∣ q) (he : q/2*2 = q) (hd : q ∣ N) {p : Path} (hp : p.length = n)
    (w : Sample N L) (hw : success (digitGate he hd) n p w = 1) :
    1/4 ≤ P.W (p ++ [false]) (Weight.phases (n+1) N
      (center (N^(leaf n p false)) (index (leaf n p) w).1)
      (center (N^(leaf n p true)) (index (leaf n p) w).2)) := by
  have heq : (p ++ [false]).length = n+1 := by simp [hp]
  apply P.lower _ heq
  intro v hv hn
  obtain ⟨hu,hne⟩ := mem_anc.mp hv
  have hh : v.val <+: p := by
    have hl : v.val.length < (p ++ [false]).length :=
      lt_of_not_ge (fun h => hne (hu.eq_of_length_le h))
    rw [List.prefix_iff_eq_take]
    have e := List.prefix_iff_eq_take.mp hu
    rw [List.take_append_of_le_length (by omega)] at e
    exact e
  have ht := (lt_both v.property heq.le).mpr ⟨hu,hne⟩
  have hx : x (n+1) v.val < leaf n p false := ht.1
  have hy : y (n+1) v.val < leaf n p true := ht.2
  have hg := (success_iff _ _ _ _).mp hw v.val hh hn
  rw [event,digitGate_hit] at hg
  split_ifs at hg with h
  · apply hP
    change ‖N^(x (n+1) v.val) • (↑(midpoint (digits w false) (leaf n p false)) : UnitAddCircle) -
      N^(y (n+1) v.val) • (↑(midpoint (digits w true) (leaf n p true)) : UnitAddCircle)‖ ≤ _
    rw [← AddCircle.coe_nsmul,← AddCircle.coe_nsmul,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_pow]
    apply arc_of_digits hq
    rw [floor_block hd _ hx,floor_block hd _ hy,Int.cast_natCast,Int.cast_natCast]
    exact h
  · norm_num at hg
end Bidisc.Weights
end

/-! ## DyadicTheorem -/

noncomputable section
namespace Quilt
open Finset
variable {N L : ℕ} [NeZero N]

open Filter Bidisc.Weights Bidisc.Sampling MeasureTheory

theorem choose_scales (n : ℕ) :
    ∃ (m : ℕ) (_ : 8 ≤ 2^m) (G : Gate (Fin (2^m))),
    TreeBound n (show 0 < 2^m by positivity) (fun p => chosen G (size (n+1)) n p.val) := by
  have grow : Tendsto (fun m : ℕ => (2:ℕ)^m) atTop atTop :=
    tendsto_atTop_mono (fun m => (Nat.lt_two_pow_self (n := m)).le) tendsto_id
  obtain ⟨r,hr,P,hP⟩ := ((eventually_ge_atTop 2).and
    (grow.eventually (eventually_weight n))).exists
  have hq : 4 ∣ 2^r := pow_dvd_pow 2 hr
  have he : 2^r / 2 * 2 = 2^r := Nat.div_mul_cancel (dvd_trans (by decide : 2 ∣ 4) hq)
  obtain ⟨m,hm,hN,hn,hc,hD⟩ := ((eventually_ge_atTop r).and
    (grow.eventually ((eventually_ge_atTop 8).and
      ((eventually_ge_atTop (size (n+1))).and (Transfer.coefficients P n))))).exists
  have hd : 2^r ∣ 2^m := pow_dvd_pow 2 hm
  let G := digitGate he hd
  refine ⟨m,hN,G,tree_sample P n _ hN hn hc hD _ (fun p => chosen_subset G _ _ _) ?_⟩
  intro p z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact P.lower_at_index hP hq he hd (mem_paths.mp p.property) w (mem_filter.mp hw).2

theorem equal_area (N n : ℕ) (p : List Bool) (hp : p ∈ paths n) (z : ℕ × ℕ) :
    volume.real (box N (leaf n p) z) = ((N:ℝ)^(size (n+1)+n))⁻¹ := by
  rw [box_area,area,← pow_add, leaf_sum (mem_paths.mp hp)]

theorem dyadic (n : ℕ) :
    ∃ (m : ℕ) (_ : 8 ≤ 2^m) (s : List Bool → Finset (ℕ × ℕ)),
      (∀ p ∈ paths n, s p ⊆ cells (2^m) (leaf n p)) ∧
      (∀ p ∈ paths n, ∀ z ∈ s p, volume.real (box (2^m) (leaf n p) z) =
        (((2^m:ℕ):ℝ)^(size (n+1)+n))⁻¹) ∧
      (∑ p ∈ paths n, area (2^m) (leaf n p) * ((s p).card : ℝ)) = 1 ∧
      packed m n s ∧
      volume.real (⋃ p ∈ paths n, ⋃ z ∈ s p, box (2^m) (leaf n p) z) ≤ 4 / ((n:ℝ)+4) ∧
      TreeBound n (show 0 < 2^m by positivity) (fun p => s p.val) := by
  obtain ⟨m,hm,G,hG⟩ := choose_scales n
  let L := size (n+1)
  have h : Inside L n 0 := by intro b; simp [L]
  have hpos : 0 < m := Nat.pos_of_ne_zero (by intro e; subst m; norm_num at hm)
  have hs : ∀ p ∈ paths n, chosen G L n p ⊆ cells (2^m) (leaf n p) :=
    fun p _ => chosen_subset G _ _ p
  refine ⟨m,hm,chosen G L n,hs,fun p hp z _ => equal_area _ _ p hp z,
    selected_mass G h,selected_pack hpos G h,?_,hG⟩
  have he : ∀ p ∈ paths n, Fits (leaf n p) (fun _ => L) :=
    fun _ hp b => (leaf_lt (mem_paths.mp hp) b).le
  rw [volume_union _ _ he hs]
  exact selected_union G h _ (fun _ => Nat.le_succ _) he

end Quilt
end

/-! ## TestEnergy -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

open Bidisc.Sampling

theorem signs_lower {ι : Type} (I : Finset ι) (z : ι → Bidisk) (a : ι → ℝ)
    (U : Set Pair) (ha : ∀ i ∈ I, 0 ≤ a i) (hm : ∑ i ∈ I, a i = 1)
    (hs : ∀ f : H2, ∑ i ∈ I, a i * ‖evalTwo f (z i)‖^2 ≤ 8608 * ‖f‖^2)
    (he : ∀ i ∈ I, ENNReal.ofReal ((1/32768:ℝ)^2 * a i) ≤
      productEnergy ((a i : ℂ) • kernelVector (z i)) U) :
    ∃ b : H2, HankelAt 8608 b ∧ ENNReal.ofReal ((1/32768:ℝ)^2) ≤ productEnergy b U := by
  obtain ⟨ε,hε,h⟩ := signed_energy I (fun i => (a i : ℂ) • kernelVector (z i)) U
  refine ⟨_,signed_sampling I z a (fun i => kernelVector (z i)) ha (fun i _ => kernel_inner _)
    hs ε (fun i _ => hε i),le_trans ?_ h⟩
  apply le_trans _ (sum_le_sum he)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (sq_nonneg _) (ha i hi)),
    ← mul_sum,hm,mul_one]

theorem scale_ge {N n : ℕ} (hN : 8 ≤ N) {p : List Bool} (hp : p ∈ Quilt.paths n) (b : Bool) :
    2 ≤ N^(Quilt.leaf n p b) := by
  have he := Quilt.mem_paths.mp hp
  have hs : 1 ≤ Quilt.leaf n p b := Quilt.rank_pos b (a := p ++ [false]) (n := n+1)
    (by simp [he]) (by simp)
  have := Nat.pow_le_pow_right (show 0 < N by omega) hs
  rw [pow_one] at this
  omega

abbrev Cell := (_ : List Bool) × (ℕ × ℕ)

def point {N : ℕ} [NeZero N] (n : ℕ) (i : Cell) : Bidisk :=
  sample (pow_pos (NeZero.pos N) (Quilt.leaf n i.1 false))
    (pow_pos (NeZero.pos N) (Quilt.leaf n i.1 true)) i.2

open Quilt in
theorem collect_energy {n N L : ℕ} [NeZero N] (G : Gate (Fin N)) (f : H2) :
    ∑ i ∈ (paths n).sigma (chosen G L n), Quilt.area N (leaf n i.1) *
      ‖evalTwo f (point (N := N) n i)‖^2 =
    treeEnergy n (NeZero.pos N) (fun p => chosen G L n p.val) (evalTwo f) := by
  rw [sum_sigma]
  simp only [← mul_sum, point, Quilt.area, treeEnergy, samplingEnergy,Nat.cast_pow]
  exact (sum_coe_sort _ _).symm

open Quilt in
theorem collect_mass {n N L : ℕ} [NeZero N] (G : Gate (Fin N)) (h : Inside L n 0) :
    ∑ i ∈ (paths n).sigma (chosen G L n), Quilt.area N (leaf n i.1) = 1 := by
  rw [sum_sigma]
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using selected_mass G h

end Bidisc.Merged
end

/-! ## LocalEnergy -/

/-! A lower bound for the product-energy integral of one weighted kernel. -/
noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal ComplexConjugate

/-- A square with side length r fits in every disc of radius r. -/
theorem disc_area (z : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (r ^ 2) ≤ volume (ball z r) := by
  let S := Set.Ioo (z.re-r/2) (z.re+r/2) ×ˢ Set.Ioo (z.im-r/2) (z.im+r/2)
  have hc : Complex.measurableEquivRealProd ⁻¹' S ⊆ ball z r := by
    intro w hw
    change (z.re-r/2 < w.re ∧ w.re < z.re+r/2) ∧
      (z.im-r/2 < w.im ∧ w.im < z.im+r/2) at hw
    rw [mem_ball,dist_eq_norm]
    have h1 : |(w-z).re| < r/2 := by rw [Complex.sub_re,abs_lt]; constructor <;> linarith
    have h2 : |(w-z).im| < r/2 := by rw [Complex.sub_im,abs_lt]; constructor <;> linarith
    linarith only [h1,h2,Complex.norm_le_abs_re_add_abs_im (w-z)]
  refine le_trans (le_of_eq ?_) (measure_mono hc)
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet)]
  rw [volume_eq_prod,prod_prod,Real.volume_Ioo,Real.volume_Ioo,
    show z.re+r/2-(z.re-r/2) = r by ring, show z.im+r/2-(z.im-r/2) = r by ring,
    ENNReal.ofReal_pow hr,sq]

theorem kernel_density (z w : ℂ) (l : ℝ) (hz : ‖z‖ < 1) (hz' : 1/2 ≤ ‖z‖)
    (hl : 1 - ‖z‖ ^ 2 = l) (hw : w ∈ ball z (l/16)) :
    ‖w‖ < 1 ∧ 1/(128*l) ≤ ‖(l:ℂ) * (conj z / (1 - conj z * w)^2)‖^2 * (1 - ‖w‖^2) := by
  have hp : 0 < l := by nlinarith [norm_nonneg z]
  rw [mem_ball,dist_eq_norm] at hw
  have ht := norm_sub_norm_le w z
  have hw' : ‖w‖ < 1 := by nlinarith [sq_nonneg (1-‖z‖)]
  have hw'' : l/2 ≤ 1 - ‖w‖^2 := by
    have h := mul_le_mul_of_nonneg_right ((ht.trans hw.le)) (add_nonneg (norm_nonneg w) (norm_nonneg z))
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hw'.le hz.le) hp.le]
  have hdiff : ‖(1 - conj z * w) - (l:ℂ)‖ ≤ l/16 := by
    have h : (1 - conj z * w) - (l:ℂ) = conj z * (z-w) := by
      rw [← hl,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,
        mul_sub,Complex.conj_mul']
      ring
    rw [h,norm_mul,Complex.norm_conj,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans hw.le
  have hl' : ‖(l:ℂ)‖ = l := by rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
  have hbot : 0 < ‖1 - conj z * w‖ := by
    have h := norm_sub_norm_le (l:ℂ) (1 - conj z * w)
    rw [norm_sub_rev (l:ℂ)] at h
    linarith
  have htop : ‖1 - conj z * w‖ ≤ 2*l := by
    linarith [norm_sub_norm_le (1 - conj z * w) (l:ℂ)]
  have hd : 1/(8*l) ≤ ‖(l:ℂ) * (conj z / (1 - conj z * w)^2)‖ := by
    rw [norm_mul,hl',norm_div,Complex.norm_conj,norm_pow,← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [pow_le_pow_left₀ hbot.le htop 2,
      mul_le_mul_of_nonneg_left hz' (sq_nonneg l)]
  refine ⟨hw',?_⟩
  have h := mul_le_mul (pow_le_pow_left₀ (by positivity) hd 2) hw'' (by positivity)
    (sq_nonneg _)
  exact (by field_simp; ring : 1/(128*l) = (1/(8*l))^2 * (l/2)).trans_le h

theorem single_energy (z : Bidisk) (l m : ℝ) (U : Set Pair) (h1 : 1/2 ≤ ‖z.val.1‖)
    (h2 : 1/2 ≤ ‖z.val.2‖) (hl : 1 - ‖z.val.1‖^2 = l) (hm : 1 - ‖z.val.2‖^2 = m)
    (hsub : ball z.val.1 (l/16) ×ˢ ball z.val.2 (m/16) ⊆ carlesonTent U)
    (b : H2) (hd : ∀ p : ℂ × ℂ, ‖p.1‖ < 1 → ‖p.2‖ < 1 →
      mixedDerivative b p = ((l*m:ℝ):ℂ) * ((conj z.val.1 / (1 - conj z.val.1 * p.1)^2) *
        (conj z.val.2 / (1 - conj z.val.2 * p.2)^2))) :
    ENNReal.ofReal ((1/32768:ℝ)^2 * (l*m)) ≤ productEnergy b U := by
  have hl' : 0 < l := by nlinarith [norm_nonneg z.val.1,z.prop.1]
  have hm' : 0 < m := by nlinarith [norm_nonneg z.val.2,z.prop.2]
  let S := ball z.val.1 (l/16) ×ˢ ball z.val.2 (m/16)
  let d := 1/(128*l) * (1/(128*m))
  unfold productEnergy
  refine le_trans ?_ (lintegral_mono_set hsub)
  refine le_trans ?_ (setLIntegral_mono' (f := fun _ => ENNReal.ofReal d)
    (show MeasurableSet S from measurableSet_ball.prod measurableSet_ball) ?_)
  · rw [setLIntegral_const]
    have hprod : ENNReal.ofReal ((l/16)^2 * (m/16)^2) ≤ volume S := by
      unfold S
      rw [volume_eq_prod,prod_prod,ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul' (disc_area _ _ (by positivity)) (disc_area _ _ (by positivity))
    refine le_trans (le_of_eq ?_) (mul_le_mul' (le_refl (ENNReal.ofReal d)) hprod)
    rw [← ENNReal.ofReal_mul (show 0 ≤ d by unfold d; positivity)]
    congr 1
    unfold d
    field_simp
    ring
  intro p hp
  obtain ⟨hp1,hp1'⟩ := kernel_density _ _ _ z.prop.1 h1 hl hp.1
  obtain ⟨hp2,hp2'⟩ := kernel_density _ _ _ z.prop.2 h2 hm hp.2
  apply ENNReal.ofReal_le_ofReal
  rw [hd p hp1 hp2,Complex.ofReal_mul]
  refine (mul_le_mul hp1' hp2' (by positivity) ((by positivity : 0 ≤ 1/(128*l)).trans hp1')).trans_eq ?_
  simp only [norm_mul]
  ring

end Bidisc.Merged
end

/-! ## BallTent -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Angles Bidisc.Radial Bidisc.Analytic

/-- An elementary small-angle estimate suffices on the selected arcs. -/
private theorem angle_bound {l : ℝ} (hl : 0 < l) (hu : l ≤ 1/2) {z : ℂ}
    (hre : 1-l ≤ z.re) (him : |z.im| ≤ l/16) :
    |z.arg / (2 * Real.pi)| ≤ l/2 := by
  have hsin : l/2 ≤ Real.sin l := by
    have H := Real.sin_bound (x := l) (by rw [abs_of_pos hl]; linarith)
    rw [abs_of_pos hl] at H
    have h {n : ℕ} (hn : n ≠ 0) := pow_le_of_le_one hl.le (show l ≤ 1 by linarith) hn
    linarith [(abs_le.mp H).1,h (show (3:ℕ) ≠ 0 by decide),h (show (4:ℕ) ≠ 0 by decide)]
  have hn := hre.trans (Complex.re_le_norm z)
  have he : |Real.sin z.arg| ≤ l/2 := by
    rw [Complex.sin_arg,abs_div,abs_of_nonneg (norm_nonneg _),div_le_iff₀ (by linarith : 0 < ‖z‖)]
    nlinarith
  have harg : |z.arg| ≤ l := by
    apply le_of_not_gt
    intro h
    have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := l) (by linarith [Real.pi_pos])
      (Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ z.re)) h
    rcases le_total 0 z.arg with h₁|h₁
    · rw [abs_of_nonneg h₁] at hs
      linarith [(abs_le.mp he).2]
    · rw [abs_of_nonpos h₁,Real.sin_neg] at hs
      linarith [(abs_le.mp he).1]
  rw [abs_div,abs_of_pos (by positivity : 0 < 2 * Real.pi),div_le_iff₀ (by positivity)]
  nlinarith [Real.two_le_pi]

/-- A fixed fraction of the interval length fits about the sampling point. -/
theorem ball_subset_square {x : UnitAddCircle} {l : ℝ} (hl : 0 < l) (hu : l ≤ 1/2) :
    Metric.ball ((Real.sqrt (1-l):ℂ)*phase x) (l/16) ⊆ {p | inSquare x l p} := by
  intro z hz
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have hx : phase x ≠ 0 := norm_pos_iff.mp (by simp)
  let w := z / phase x
  let r := Real.sqrt (1-l)
  have hw : ‖w - (r:ℂ)‖ < l/16 := by
    unfold w
    rw [div_sub' hx,mul_comm (phase x),norm_div,phase_norm,div_one]
    exact hz
  have hr : 1 - 7*l/8 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hr' : r ≤ 1 - l/2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg l]⟩
  have hrn : ‖(r:ℂ)‖ = r := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hre : 1-l ≤ w.re := by
    have h := (Complex.abs_re_le_norm _).trans_lt hw
    rw [Complex.sub_re,Complex.ofReal_re] at h
    linarith [(abs_lt.mp h).1]
  have him : |w.im| ≤ l/16 := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
      (Complex.abs_im_le_norm _).trans hw.le
  have hnorm : ‖w‖ < 1 := by linarith [norm_sub_norm_le w (r:ℂ)]
  refine ⟨x + ((w.arg / (2*Real.pi) : ℝ):UnitAddCircle),
    ⟨_,angle_bound hl hu hre him,rfl⟩,‖w‖,⟨hre.trans (Complex.re_le_norm _),hnorm⟩,?_⟩
  rw [phase_add,phase_real,mul_div_cancel₀ _ (by positivity),circleMap_zero,
    Complex.ofReal_one,one_mul,mul_comm (phase x),← mul_assoc,Complex.norm_mul_exp_arg_mul_I]
  exact (div_mul_cancel₀ z hx).symm

theorem balls_subset_tent {x y : UnitAddCircle} {l m : ℝ} {U : Set Pair}
    (hl : 0 < l) (hu : l ≤ 1/2) (hm : 0 < m) (hv : m ≤ 1/2)
    (hU : ∀ s t, inArc x l s → inArc y m t → axes s t ∈ U) :
    Metric.ball ((Real.sqrt (1-l):ℂ)*phase x) (l/16) ×ˢ
      Metric.ball ((Real.sqrt (1-m):ℂ)*phase y) (m/16) ⊆ carlesonTent U := by
  rintro p ⟨h₁,h₂⟩
  exact ⟨x,y,l,m,⟨hl,by linarith⟩,⟨hm,by linarith⟩,hU,
    ball_subset_square hl hu h₁,ball_subset_square hm hv h₂⟩

end Bidisc.Merged
end

/-! ## OneEnergy -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Metric
open scoped ENNReal ComplexConjugate

theorem one_energy (z : Bidisk) (l m : ℝ) (U : Set Pair) (h1 : 1/2 ≤ ‖z.val.1‖)
    (h2 : 1/2 ≤ ‖z.val.2‖) (hl : 1 - ‖z.val.1‖^2 = l) (hm : 1 - ‖z.val.2‖^2 = m)
    (hsub : ball z.val.1 (l/16) ×ˢ ball z.val.2 (m/16) ⊆ carlesonTent U) :
    ENNReal.ofReal ((1/32768:ℝ)^2 * (l*m)) ≤
      productEnergy (((l*m:ℝ):ℂ) • kernelVector z) U := by
  apply single_energy z l m U h1 h2 hl hm hsub
  intro p h₁ h₂
  rw [derivative_smul p ⟨h₁,h₂⟩,kernel_mixed z p h₁ h₂]

open Bidisc.Sampling AddCircle
attribute [local instance] Real.fact_zero_lt_one

private theorem sample_radius {s : ℕ} (hs : 2 ≤ s) (a : UnitAddCircle) :
    1/2 ≤ ‖(Sampling.radius s : ℂ) * fourier 1 a‖ ∧
    1 - ‖(Sampling.radius s : ℂ) * fourier 1 a‖^2 = (s:ℝ)⁻¹ ∧ (s:ℝ)⁻¹ ≤ 1/2 := by
  have hp : (s:ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have h := (radius_mem (show 0 < s by omega)).1
  have he : (Sampling.radius s)^2 = 1 - (s:ℝ)⁻¹ :=
    Real.sq_sqrt (by linarith)
  simp [norm_mul,Complex.norm_real,Real.norm_of_nonneg h]
  exact ⟨by nlinarith,by linarith,by simpa using hp⟩

theorem sample_energy {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (k : ℕ × ℕ) (U : Set Pair)
    (hU : ∀ a b, inArc (center s k.1) (s:ℝ)⁻¹ a → inArc (center t k.2) (t:ℝ)⁻¹ b →
      axes a b ∈ U) :
    ENNReal.ofReal ((1/32768:ℝ)^2 * ((s:ℝ)*t)⁻¹) ≤
      productEnergy (((((s:ℝ)*t)⁻¹ : ℝ) : ℂ) • kernelVector (sample (s := s) (t := t) (by omega) (by omega) k)) U := by
  obtain ⟨hs1,hs2,hs3⟩ := sample_radius hs (center s k.1)
  obtain ⟨ht1,ht2,ht3⟩ := sample_radius ht (center t k.2)
  have hs0 : 0 < s := by omega
  have ht0 : 0 < t := by omega
  rw [mul_inv]
  refine one_energy _ _ _ _ hs1 ht1 hs2 ht2 ?_
  simp only [sample, Sampling.radius, fourier_one]
  exact balls_subset_tent (by positivity) hs3 (by positivity) ht3 hU

end Bidisc.Merged
end

/-! ## BigEnergy -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

open Quilt in
theorem finite_energy (n : ℕ) :
    ∃ U : Set Bidisc.Angles.Pair, IsOpen U ∧ volume U ≤ ENNReal.ofReal (5/((n:ℝ)+4)) ∧
      ∃ b : H2, HankelAt 8608 b ∧ ENNReal.ofReal ((1/32768:ℝ)^2) ≤ productEnergy b U := by
  obtain ⟨m,hm,G,hG⟩ := choose_scales n
  let L := Quilt.size (n+1)
  have h : Inside L n 0 := by intro b; simp [L]
  obtain ⟨U,hU,hvol,hsub⟩ := open_selected G h
  refine ⟨U,hU,hvol,signs_lower ((paths n).sigma (chosen G L n)) (point (N := 2^m) n)
    (fun i => Quilt.area (2^m) (leaf n i.1)) U (fun _ _ => by unfold Quilt.area; positivity)
    (collect_mass G h) (fun f => (collect_energy G f).le.trans (hG.1 f)) ?_⟩
  rintro ⟨p,z⟩ hz
  obtain ⟨hp,hz⟩ := mem_sigma.mp hz
  have E := sample_energy (scale_ge hm hp false) (scale_ge hm hp true) z U (hsub p hp z hz)
  simpa only [point,Quilt.area,Nat.cast_pow] using E

theorem unbounded_energy (M : ℝ) :
    ∃ U : Set Pair, IsOpen U ∧ ∃ b : H2, HankelAt 8608 b ∧
      ENNReal.ofReal M * volume U < productEnergy b U := by
  let c : ℝ := (1/32768:ℝ)^2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max M 0 * 5 / c)
  obtain ⟨U,hU,hvol,b,hb,hE⟩ := finite_energy n
  refine ⟨U,hU,b,hb,lt_of_lt_of_le ?_ hE⟩
  apply lt_of_le_of_lt (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left M 0)) hvol)
  rw [← ENNReal.ofReal_mul (le_max_right _ _)]
  apply (ENNReal.ofReal_lt_ofReal_iff hc).mpr
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have he := (div_lt_iff₀ hc).mp hn
  nlinarith

end Bidisc.Merged
end

/-! ## BMOBall -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem energy_closed (U : Set Pair) (r : ℝ≥0∞) :
    IsClosed {b : H2 | productEnergy b U ≤ r} := by
  apply IsSeqClosed.isClosed
  intro b a hb ha
  change (∫⁻ p in carlesonTent U, densityBMO a p) ≤ r
  have H := lintegral_liminf_le' (fun n => density_meas (b n) U)
  refine le_trans ?_ (H.trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [ae_tent U] with p hp
    obtain ⟨L,hL⟩ := mixedLinear p hp
    have hc : Continuous (fun x => densityBMO x p) := by
      simp only [densityBMO,hL]
      exact ENNReal.continuous_ofReal.comp
        ((((L.continuous.norm).pow 2).mul continuous_const).mul continuous_const)
    exact ((hc.continuousAt.tendsto.comp ha).liminf_eq).ge
  · have hu : ∀ᶠ n in atTop, productEnergy (b n) U ≤ r := Eventually.of_forall hb
    exact (liminf_le_liminf hu).trans_eq tendsto_const_nhds.liminf_eq

theorem hankel_closed (C : ℝ) : IsClosed {b : H2 | HankelAt C b} := by
  apply IsSeqClosed.isClosed
  intro b a hb ha
  intro f hf g
  obtain ⟨v,hv,_⟩ := product_lift f hf g
  rw [form_identity hv]
  apply le_of_tendsto ((ha.inner tendsto_const_nhds).norm)
  exact Eventually.of_forall fun n => by
    rw [← form_identity hv]
    exact hb n f hf g

theorem HankelAt.norm_bound {C : ℝ} {a : H2} (ha : HankelAt C a) : ‖a‖ ≤ C := by
  have H := ha _ (finite_basis 0 0) a
  have id : ∀ᵐ t, onT a t = onT (basis 0 0) t * onT a t := by
    filter_upwards [torus_reads.unit] with t ht
    rw [ht,one_mul]
  have h₁ : ‖basis 0 0‖ = 1 := orthonormal_mFourier.1 _
  rw [form_identity id,h₁,mul_one,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at H
  have hC := ha _ (finite_basis 0 0) (basis 0 0)
  rw [h₁,mul_one,mul_one] at hC
  nlinarith [le_trans (norm_nonneg _) hC]

theorem HankelAt.neg {C : ℝ} {a : H2} (ha : HankelAt C a) : HankelAt C (-a) := by
  intro f hf g
  obtain ⟨v,hv,_⟩ := product_lift f hf g
  rw [form_identity hv,inner_neg_left,norm_neg,← form_identity hv]
  exact ha f hf g

theorem HankelAt.segment {C : ℝ} {a b : H2} (ha : HankelAt C a) (hb : HankelAt C b)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    HankelAt C (((1-t : ℝ) : ℂ) • a + (t : ℂ) • b) := by
  intro f hf g
  obtain ⟨v,hv,_⟩ := product_lift f hf g
  have ha' := ha f hf g
  have hb' := hb f hf g
  rw [form_identity hv] at ha' hb'
  rw [form_identity hv,inner_add_left,inner_smul_left,inner_smul_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ht'),Real.norm_of_nonneg ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hb' ht)).trans_eq (by ring)

theorem HankelAt.close {C : ℝ} {a b : H2} (ha : HankelAt C a) (hb : HankelAt C b)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (((1-t : ℝ) : ℂ) • a + (t : ℂ) • b) a ≤ t * (C + C) := by
  have e : ((1-t : ℝ) : ℂ) • a + (t : ℂ) • b - a = (t : ℂ) • (b-a) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,smul_sub]
    abel
  rw [dist_eq_norm,e,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le b a).trans (add_le_add hb.norm_bound ha.norm_bound)) ht

end Bidisc.Merged
end

/-! ## BMOUniform -/

/-!
The ball of symbols satisfying a fixed Hankel bound is closed in H².
By Baire's theorem, a pointwise open set estimate on this ball is uniform
on some relative neighbourhood. Small convex perturbations in opposite
directions give a uniform bound on the whole ball.
-/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem product_bmo_of_large (C : ℝ)
    (h : ∀ M : ℝ, ∃ U : Set Pair, IsOpen U ∧ ∃ b : H2, HankelAt C b ∧
      ENNReal.ofReal M * volume U < productEnergy b U) :
    ∃ b : H2, HankelBound b ∧ ¬ ProductBMO b := by
  by_contra! hAll
  let K := {b : H2 | HankelAt C b}
  letI : CompleteSpace K := (hankel_closed C).completeSpace_coe
  obtain ⟨_,_,b₀,h₀,_⟩ := h 1
  letI : Nonempty K := ⟨⟨b₀,h₀⟩⟩
  let V (n : ℕ) := {b : K | ∀ U : Set Pair, IsOpen U →
    productEnergy b.val U ≤ ENNReal.ofReal (n:ℝ) * volume U}
  have cl (n : ℕ) : IsClosed (V n) := by
    apply IsSeqClosed.isClosed
    intro b a hb ha U hU
    exact (energy_closed U _).isSeqClosed (fun k => hb k U hU)
      (continuous_subtype_val.continuousAt.tendsto.comp ha)
  have cover : ⋃ n, V n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro b
    obtain ⟨c,hc⟩ := hAll b.val ⟨C,b.property⟩
    obtain ⟨n,hn⟩ := exists_nat_ge c
    exact Set.mem_iUnion.mpr ⟨n,fun U hU =>
      (hc U hU).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hn) le_rfl)⟩
  obtain ⟨n,a,ha⟩ := nonempty_interior_of_iUnion_of_closed cl cover
  obtain ⟨δ,hδ,hV⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨t,ht,ht',htδ⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * (C + C) < δ := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have H : Tendsto (fun t : ℝ => t * (C + C)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hid.mul_const (C + C)
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
      (hid.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).mono fun _ ht => ht.le
    exact (hpos.and (hle.and (H.eventually (gt_mem_nhds hδ)))).exists
  obtain ⟨U,hU,b,hb,hE⟩ := h (n / t^2)
  let x := ((1-t : ℝ) : ℂ) • a.val
  have B (y : H2) (hy : HankelAt C y) :
      productEnergy (x + (t : ℂ) • y) U ≤ ENNReal.ofReal (n:ℝ) * volume U := by
    have ha' : HankelAt C a.val := a.property
    let z : K := ⟨x + (t : ℂ) • y,ha'.segment hy ht.le ht'⟩
    have hz : z ∈ Metric.ball a δ := by
      rw [Metric.mem_ball,Subtype.dist_eq]
      exact lt_of_le_of_lt (ha'.close hy ht.le) htδ
    exact hV hz U hU
  have G : productEnergy ((t : ℂ) • b) U ≤ ENNReal.ofReal (n:ℝ) * volume U := by
    rcases energy_choice x ((t : ℂ) • b) U with h₁ | h₂
    · exact le_trans le_add_self (h₁.trans (B b hb))
    · have h' := B (-b) hb.neg
      rw [smul_neg,← sub_eq_add_neg] at h'
      exact le_trans le_add_self (h₂.trans h')
  rw [energy_smul,Complex.norm_real,Real.norm_of_nonneg ht.le] at G
  have hlt := ENNReal.mul_lt_mul_left' (show ENNReal.ofReal (t^2) ≠ 0 by positivity)
    ENNReal.ofReal_ne_top hE
  rw [← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _),mul_div_cancel₀ _ (by positivity)] at hlt
  exact not_lt_of_ge G hlt

end Bidisc.Merged
end

/-! ## DirectBMO -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- The product BMO counterexample from the signed kernels of the dyadic family. -/
theorem product_bmo :
    ∃ b : H2, HankelBound b ∧ ¬ ProductBMO b :=
  product_bmo_of_large 8608 unbounded_energy

end Bidisc.Merged
end

/-! ## BMOReal -/

/-!
For functions that agree with the analytic extension inside the bidisc,
each of the four mixed real partial derivatives is the mixed complex
derivative multiplied by a unimodular constant.
-/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def realMixed (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) (u v : ℂ) : ℂ :=
  deriv (fun s : ℝ => deriv (fun t : ℝ => F (p.1 + s • u, p.2 + t • v)) 0) 0

def mixedGradientSq (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℝ :=
  ‖realMixed F p 1 1‖^2 + ‖realMixed F p 1 Complex.I‖^2 +
    ‖realMixed F p Complex.I 1‖^2 + ‖realMixed F p Complex.I Complex.I‖^2

private theorem directional {F : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt F d z) (u : ℂ) :
    HasDerivAt (fun s : ℝ => F (z + s • u)) (d * u) 0 := by
  have H : HasDerivAt (fun s : ℝ => z + s • u) u 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z)
  have he : HasDerivAt F d (z + (0:ℝ) • u) := by simpa using h
  exact he.comp 0 H

private theorem interior_line {z : ℂ} (hz : ‖z‖ < 1) (u : ℂ) :
    ∀ᶠ s : ℝ in 𝓝 0, ‖z + s • u‖ < 1 := by
  have C : Continuous (fun s : ℝ => ‖z + s • u‖) := by fun_prop
  exact C.continuousAt.eventually (gt_mem_nhds (by simpa using hz))

theorem realMixed_eq {F : ℂ × ℂ → ℂ} {b : H2} (he : Set.EqOn F (extension (inject b)) domain)
    (p : ℂ × ℂ) (hp : p ∈ domain) (u v : ℂ) :
    realMixed F p u v = mixedDerivative b p * v * u := by
  let L := testLinear (inject b)
  let A (d : Bool) (z : ℂ) := Ring.inverse (denom d z)
  have D (d : Bool) (z : ℂ) (hz : ‖z‖ < 1) : HasDerivAt (A d) (deriv (A d) z) z := by
    have H : Differentiable ℂ (denom d) := by unfold denom; fun_prop
    exact ((H z).inverse (denom_unit d hz)).hasDerivAt
  let G (z : ℂ) := L (A true z * deriv (A false) p.2)
  have Dw (z : ℂ) : HasDerivAt (fun w : ℂ => extension (inject b) (z,w)) (G z) p.2 :=
    L.hasFDerivAt.comp_hasDerivAt p.2 ((D false p.2 hp.2).const_mul (A true z))
  have Dz : HasDerivAt G (mixedDerivative b p) p.1 := by
    unfold mixedDerivative
    simp_rw [fun z => (Dw z).deriv]
    have H : HasDerivAt G (L (deriv (A true) p.1 * deriv (A false) p.2)) p.1 :=
      L.hasFDerivAt.comp_hasDerivAt p.1 ((D true p.1 hp.1).mul_const (deriv (A false) p.2))
    exact H.differentiableAt.hasDerivAt
  apply HasDerivAt.deriv
  apply (directional (Dz.mul_const v) u).congr_of_eventuallyEq
  filter_upwards [interior_line hp.1 u] with s hs
  apply HasDerivAt.deriv
  apply (directional (Dw _) v).congr_of_eventuallyEq
  filter_upwards [interior_line hp.2 v] with t ht
  exact he (show (p.1 + s • u,p.2 + t • v) ∈ domain from ⟨hs,ht⟩)

theorem mixedGradientSq_eq {F : ℂ × ℂ → ℂ} {b : H2}
    (he : Set.EqOn F (extension (inject b)) domain) (p : ℂ × ℂ) (hp : p ∈ domain) :
    mixedGradientSq F p = 4 * ‖mixedDerivative b p‖^2 := by
  simp only [mixedGradientSq,realMixed_eq he p hp,norm_mul,Complex.norm_I,norm_one,mul_one]
  ring

end Bidisc.Merged
end

/-! ## PoissonBoundary -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- Product Poisson integral of the boundary values, used only inside the bidisc. -/
def poisson (b : H2) (p : ℂ × ℂ) : ℂ :=
  ∫ t : Pair, ((P p.1 (t true) * P p.2 (t false) : ℝ):ℂ) * onT b t

private def poissonMap (p : Bidisk) : H2 →L[ℂ] ℂ :=
  (pairingC ⟨fun x => pk p x,Complex.continuous_ofReal.comp (pk_cont p)⟩).comp incl

private theorem poissonMap_eq (b : H2) (p : Bidisk) : poissonMap p b = poisson b p.val := by
  change (∫ t, (pk p t:ℂ) * forget b t) = ∫ t, (pk p t:ℂ) * onT b t
  apply integral_congr_ae
  filter_upwards [forget_ae b] with t ht
  rw [ht]

private theorem poisson_basis (p : Bidisk) (i j : ℕ) :
    poissonMap p (basis i j) = functional p (basis i j) := by
  rw [poissonMap_eq]
  change poisson (basis i j) p.val = evalTwo (basis i j) p
  rw [eval_basis]
  refine Eq.trans ?_ (double_eval p (fun z w => z^i * w^j)
    (by fun_prop) (by intro; fun_prop) (by fun_prop))
  apply integral_congr_ae
  filter_upwards [torus_reads.mono i j] with t ht
  rw [ht]
  rfl

theorem poisson_extension (b : H2) (p : Bidisk) :
    poisson b p.val = extension (inject b) p.val := by
  rw [extension_eq,← poissonMap_eq]
  change poissonMap p b = functional p b
  exact by_density (fun f => poissonMap p f = functional p f)
    (isClosed_eq (poissonMap p).continuous (functional p).continuous)
    (poisson_basis p) (by simp)
    (by intro f g hf hg; rw [map_add,map_add,hf,hg])
    (by intro c f hf; rw [map_smul,map_smul,hf]) b

theorem poisson_eqOn (b : H2) : Set.EqOn (poisson b) (extension (inject b)) domain :=
  fun p hp => poisson_extension b ⟨p,hp⟩

/-- The kernel used here has the usual positive real formula. -/
theorem poisson_kernel_eq {a : ℂ} (ha : ‖a‖ < 1) (t : UnitAddCircle) :
    P a t = (1 - ‖a‖^2) / ‖phase t - a‖^2 := by
  have hn : phase t * conj (phase t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one]
  have he : Complex.normSq (1 - a * conj (phase t)) = ‖phase t - a‖^2 := by
    rw [Complex.normSq_eq_norm_sq,← show (phase t - a) * conj (phase t) =
       1 - a * conj (phase t) from by rw [sub_mul,hn],
       norm_mul,RCLike.norm_conj,phase_norm,mul_one]
  have hd : 0 < ‖phase t - a‖^2 := he ▸ Complex.normSq_pos.mpr (cauchy_ne ha t)
  have hc : ‖phase t - a‖^2 = ‖a‖^2 + 1 - 2 * (a * conj (phase t)).re := by
    rw [norm_sub_rev,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,phase_norm,one_pow]
  rw [P,cauchy,Complex.inv_re,Complex.sub_re,Complex.one_re,he,← mul_div_assoc,
      div_sub' hd.ne']
  congr 1
  linarith
end Bidisc.Merged
end

/-! ## BMOGradient -/

/-! The mixed real gradient of the product Poisson integral. -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def gradientEnergy (b : H2) (U : Set Pair) : ℝ≥0∞ :=
  ∫⁻ p in carlesonTent U, ENNReal.ofReal
    (mixedGradientSq (poisson b) p * (1 - ‖p.1‖^2) * (1 - ‖p.2‖^2))

def GradientBMO (b : H2) : Prop :=
  ∃ C : ℝ, ∀ U : Set Pair, IsOpen U → gradientEnergy b U ≤ ENNReal.ofReal C * volume U

theorem gradientEnergy_eq (b : H2) (U : Set Pair) :
    gradientEnergy b U = 4 * productEnergy b U := by
  change _ = 4 * (∫⁻ p in carlesonTent U, densityBMO b p)
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_congr_ae
  filter_upwards [ae_tent U] with p hp
  rw [mixedGradientSq_eq (poisson_eqOn b) p hp,mul_assoc (4:ℝ),mul_assoc (4:ℝ),
    ENNReal.ofReal_mul (by norm_num)]
  norm_num [densityBMO]

theorem gradientBMO_iff (b : H2) : GradientBMO b ↔ ProductBMO b := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun U hU => le_trans ?_ (hC U hU)⟩
    rw [gradientEnergy_eq]
    exact le_mul_of_one_le_left' (by norm_num)
  · rintro ⟨C,hC⟩
    refine ⟨4*C,fun U hU => ?_⟩
    rw [gradientEnergy_eq,ENNReal.ofReal_mul (by norm_num),mul_assoc]
    exact mul_le_mul' (by norm_num) (hC U hU)

end Bidisc.Merged
end

/-! ## GradientFailure -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

/-- Failure of the open-set estimate for the mixed real gradient
of the product Poisson integral of a bounded Hankel symbol. -/
theorem hankel_not_bmo :
    ∃ b : H2, HankelBound b ∧ ¬ GradientBMO b := by
  obtain ⟨b,hb,h⟩ := product_bmo
  exact ⟨b,hb,fun hB => h ((gradientBMO_iff b).mp hB)⟩

end Bidisc.Merged
end

/-! ## ProjectionFailure -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem nehari_projection :
    ∃ b : H2, HankelBound b ∧
      ∀ φ : Lsq, (∃ M : ℝ, ∀ᵐ t, ‖φ t‖ ≤ M) → b ≠ H2sub.orthogonalProjection φ := by
  obtain ⟨b,hb,h⟩ := nehari
  refine ⟨b,hb,?_⟩
  rintro φ ⟨M,hM⟩ rfl
  apply h
  refine ⟨φ,M,Lp.aestronglyMeasurable φ,hM,?_⟩
  intro f _
  have E := H2sub.orthogonalProjection_inner_eq_zero φ f.val f.property
  rw [inner_sub_left,sub_eq_zero] at E
  change ⟪(H2sub.orthogonalProjection φ).val,f.val⟫_ℂ = _
  rw [← E,L2.inner_def]
  exact integral_congr_ae (ae_of_all _ (fun t => RCLike.inner_apply _ _))

end Bidisc.Merged
end

/-! ## DyadicMeasure -/

noncomputable section
namespace Quilt
open Bidisc.Analytic Bidisc.Angles Bidisc.Sampling MeasureTheory Finset
open scoped ENNReal

/-- Each cell carries its Euclidean area at the product of its two radial centers. -/
def diracFamily (N n : ℕ) [NeZero N] (s : List Bool → Finset (ℕ × ℕ)) : Measure Bidisk :=
  ∑ p ∈ paths n, ∑ k ∈ s p, ENNReal.ofReal (area N (leaf n p)) •
    Measure.dirac (sample (pow_pos (NeZero.pos N) (leaf n p false))
      (pow_pos (NeZero.pos N) (leaf n p true)) k)

variable {N n : ℕ} [NeZero N] {s : List Bool → Finset (ℕ × ℕ)}

theorem dirac_mass (hm : ∑ p ∈ paths n, area N (leaf n p) * ((s p).card : ℝ) = 1) :
    IsProbabilityMeasure (diracFamily N n s) := by
  constructor
  unfold diracFamily
  simp only [Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
    (Set.mem_univ _),smul_eq_mul,mul_one,sum_const,nsmul_eq_mul]
  have h := congrArg ENNReal.ofReal hm
  rw [ENNReal.ofReal_sum_of_nonneg (by intro p _; unfold area; positivity), ENNReal.ofReal_one] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro p _
  rw [ENNReal.ofReal_mul (by unfold area; positivity),ENNReal.ofReal_natCast,mul_comm]

theorem dirac_integral (N n : ℕ) [NeZero N] (s : List Bool → Finset (ℕ × ℕ)) (F : Bidisk → ℂ) :
    (∫⁻ z, ENNReal.ofReal (‖F z‖^2) ∂diracFamily N n s) =
      ENNReal.ofReal (treeEnergy n (NeZero.pos N) (fun p => s p.val) F) := by
  unfold diracFamily treeEnergy samplingEnergy
  simp only [lintegral_finset_sum_measure,lintegral_smul_measure,lintegral_dirac,
    smul_eq_mul,← mul_sum,Nat.cast_pow]
  erw [sum_coe_sort (paths n) (fun p =>
      area N (leaf n p) * ∑ k ∈ s p, ‖F (sample (pow_pos (NeZero.pos N) (leaf n p false))
        (pow_pos (NeZero.pos N) (leaf n p true)) k)‖^2)]
  rw [ENNReal.ofReal_sum_of_nonneg (by intro p _; unfold area; positivity)]
  apply sum_congr rfl
  intro p _
  rw [ENNReal.ofReal_mul (by unfold area; positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

theorem dirac_embedding (hb : TreeBound n (NeZero.pos N) (fun p => s p.val)) :
    (∀ F : H2, (∫⁻ z, ENNReal.ofReal (‖evalTwo F z‖^2) ∂diracFamily N n s) ≤
      ENNReal.ofReal (8608 * ‖F‖^2)) ∧
    (∀ g A, Review.hardy 2 g A →
      (∫⁻ z, ENNReal.ofReal (‖g z.val‖^2) ∂diracFamily N n s) ≤ ENNReal.ofReal (8608 * A^2)) := by
  constructor
  · intro F
    exact (dirac_integral N n s (evalTwo F)).trans_le (ENNReal.ofReal_le_ofReal (hb.1 F))
  · intro g A hg
    exact (dirac_integral N n s (fun z => g z.val)).trans_le (ENNReal.ofReal_le_ofReal (hb.2 g A hg))

theorem dyadic_measure (n : ℕ) :
    ∃ (m : ℕ) (_ : 8 ≤ 2^m) (s : List Bool → Finset (ℕ × ℕ)),
      (∀ p ∈ paths n, s p ⊆ cells (2^m) (leaf n p)) ∧
      (∀ p ∈ paths n, ∀ z ∈ s p, volume.real (box (2^m) (leaf n p) z) =
        (((2^m:ℕ):ℝ)^(size (n+1)+n))⁻¹) ∧
      (∑ p ∈ paths n, area (2^m) (leaf n p) * ((s p).card : ℝ)) = 1 ∧
      packed m n s ∧
      volume.real (⋃ p ∈ paths n, ⋃ z ∈ s p, box (2^m) (leaf n p) z) ≤ 4 / ((n:ℝ)+4) ∧
      IsProbabilityMeasure (diracFamily (2^m) n s) ∧
      (∀ F : H2, (∫⁻ z, ENNReal.ofReal (‖evalTwo F z‖^2) ∂diracFamily (2^m) n s) ≤
        ENNReal.ofReal (8608 * ‖F‖^2)) ∧
      (∀ g A, Review.hardy 2 g A →
        (∫⁻ z, ENNReal.ofReal (‖g z.val‖^2) ∂diracFamily (2^m) n s) ≤
          ENNReal.ofReal (8608 * A^2)) := by
  obtain ⟨m,hm,s,hs,he,hM,hp,hu,hb⟩ := dyadic n
  exact ⟨m,hm,s,hs,he,hM,hp,hu,dirac_mass hM,dirac_embedding hb⟩

end Quilt
end

/-! ## DiracTents -/

noncomputable section
namespace Quilt
open Bidisc.Analytic Bidisc.Angles Bidisc.Sampling Bidisc.Merged MeasureTheory Finset
open scoped ENNReal
attribute [local instance] Real.fact_zero_lt_one

theorem side_width {s : ℕ} (hs : 0 < s) : (s:ℝ)⁻¹ ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast hs)⟩

theorem center_inside {s : ℕ} (hs : 0 < s) (x : UnitAddCircle) :
    inSquare x (s:ℝ)⁻¹ ((Bidisc.Sampling.radius s : ℂ) * fourier 1 x) := by
  have hr := radius_mem hs
  have he : Bidisc.Sampling.radius s ^ 2 = 1 - (s:ℝ)⁻¹ :=
    Real.sq_sqrt (sub_nonneg.mpr (side_width hs).2)
  have hl : 1 - (s:ℝ)⁻¹ ≤ Bidisc.Sampling.radius s := by nlinarith [hr.1,hr.2]
  refine ⟨x, ⟨0,?_,by simp⟩,_,⟨hl,hr.2⟩,?_⟩
  · rw [abs_zero]
    positivity
  · rw [fourier_one]
    rfl

theorem sample_in_tent {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (k : ℕ × ℕ)
    (U : Set Bidisc.Angles.Pair)
    (hU : ∀ a b, inArc (center s k.1) (s:ℝ)⁻¹ a → inArc (center t k.2) (t:ℝ)⁻¹ b →
      Bidisc.Radial.axes a b ∈ U) :
    (sample hs ht k).val ∈ carlesonTent U :=
  ⟨_,_,_,_,side_width hs,side_width ht,hU,center_inside hs _,center_inside ht _⟩

theorem dirac_full {N n : ℕ} [NeZero N] {s : List Bool → Finset (ℕ × ℕ)}
    (hm : ∑ p ∈ paths n, area N (leaf n p) * ((s p).card : ℝ) = 1)
    (V : Set Bidisk) (hV : ∀ p ∈ paths n, ∀ k ∈ s p,
      sample (pow_pos (NeZero.pos N) (leaf n p false)) (pow_pos (NeZero.pos N) (leaf n p true)) k ∈ V) :
    diracFamily N n s V = 1 := by
  have h := dirac_mass hm
  rw [← h.measure_univ]
  unfold diracFamily
  rw [Measure.finset_sum_apply,Measure.finset_sum_apply]
  apply sum_congr rfl
  intro p hp
  rw [Measure.finset_sum_apply,Measure.finset_sum_apply]
  apply sum_congr rfl
  intro k hk
  rw [Measure.smul_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (hV p hp k hk),
    Measure.dirac_apply_of_mem (Set.mem_univ _)]

theorem dyadic_tents (n : ℕ) :
    ∃ (m : ℕ) (_ : 8 ≤ 2^m) (s : List Bool → Finset (ℕ × ℕ)),
      (∀ p ∈ paths n, s p ⊆ cells (2^m) (leaf n p)) ∧
      (∀ p ∈ paths n, ∀ z ∈ s p, volume.real (box (2^m) (leaf n p) z) =
        (((2^m:ℕ):ℝ)^(size (n+1)+n))⁻¹) ∧
      (∑ p ∈ paths n, area (2^m) (leaf n p) * ((s p).card : ℝ)) = 1 ∧
      packed m n s ∧
      volume.real (⋃ p ∈ paths n, ⋃ z ∈ s p, box (2^m) (leaf n p) z) ≤ 4 / ((n:ℝ)+4) ∧
      IsProbabilityMeasure (diracFamily (2^m) n s) ∧
      (∀ F : H2, (∫⁻ z, ENNReal.ofReal (‖evalTwo F z‖^2) ∂diracFamily (2^m) n s) ≤
        ENNReal.ofReal (8608 * ‖F‖^2)) ∧
      (∀ g A, Review.hardy 2 g A →
        (∫⁻ z, ENNReal.ofReal (‖g z.val‖^2) ∂diracFamily (2^m) n s) ≤
          ENNReal.ofReal (8608 * A^2)) ∧
      (∃ U : Set Bidisc.Angles.Pair, IsOpen U ∧ volume U ≤ ENNReal.ofReal (5/((n:ℝ)+4)) ∧
        diracFamily (2^m) n s {p | p.val ∈ carlesonTent U} = 1) := by
  obtain ⟨m,hm,G,hG⟩ := choose_scales n
  let L := size (n+1)
  have h : Inside L n 0 := by intro b; simp [L]
  have hpos : 0 < m := Nat.pos_of_ne_zero (by intro e; subst m; norm_num at hm)
  have hs : ∀ p ∈ paths n, chosen G L n p ⊆ cells (2^m) (leaf n p) :=
    fun p _ => chosen_subset G _ _ p
  have hb := dirac_embedding (s := chosen G L n) hG
  refine ⟨m,hm,chosen G L n,hs,fun p hp z _ => equal_area _ _ p hp z,
    selected_mass G h,selected_pack hpos G h,?_,dirac_mass (selected_mass G h),hb.1,hb.2,?_⟩
  · have he : ∀ p ∈ paths n, Fits (leaf n p) (fun _ => L) :=
      fun _ hp b => (leaf_lt (mem_paths.mp hp) b).le
    rw [volume_union _ _ he hs]
    exact selected_union G h _ (fun _ => Nat.le_succ _) he
  · obtain ⟨U,hU,hvol,hsub⟩ := open_selected G h
    exact ⟨U,hU,hvol,dirac_full (selected_mass G h) _
      (fun p hp k hk => sample_in_tent _ _ k U (hsub p hp k hk))⟩

end Quilt
end

/-! ## EmbeddingReview -/

noncomputable section
namespace V34
open MeasureTheory Review Bidisc.Merged
open scoped ENNReal NNReal Bidisc.Angles
attribute [local instance] Real.fact_zero_lt_one

theorem centered_tents (U : Set Torus) :
    tents U ⊆ {p : Disk2 | p.val ∈ carlesonTent U} := by
  rintro p ⟨x,r,s,hr,hs,he,h⟩
  change p.val ∈ carlesonTent U
  rw [he]
  obtain ⟨hr,hr'⟩ := hr
  obtain ⟨hs,hs'⟩ := hs
  refine ⟨x true,x false,2*(1-r),2*(1-s),⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,?_,?_,?_⟩
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact h a b (by linarith) (by linarith)
  · exact ⟨x true,⟨0,by rw [abs_zero]; linarith,by simp⟩,r,⟨by linarith,hr'⟩,rfl⟩
  · exact ⟨x false,⟨0,by rw [abs_zero]; linarith,by simp⟩,s,⟨by linarith,hs'⟩,rfl⟩

theorem square_integral {ν : Measure Disk2} {g : ℂ × ℂ → ℂ} {A : ℝ} (hg : hardy 2 g A)
    (h : eLpNorm (fun z : Disk2 => g z.val) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * A)) :
    (∫⁻ z : Disk2, ‖g z.val‖ₑ ^ 2 ∂ν) ≤ ENNReal.ofReal (5532 * A^2) := by
  have E : eLpNorm (fun z : Disk2 => g z.val) 2 ν ^ 2 = ∫⁻ z : Disk2, ‖g z.val‖ₑ ^ 2 ∂ν := by
    simpa [ENNReal.rpow_two] using eLpNorm_nnreal_pow_eq_lintegral (μ := ν)
      (f := fun z : Disk2 => g z.val) (p := 2) (by norm_num)
  rw [← E]
  apply le_trans (pow_le_pow_left' h 2)
  have hA := hg.2.1
  rw [← ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (by norm_num)]

/-- The embedding and both divergent integrals for a single measure.
The final two conclusions give weak factorisation failure and the failure
of the open set condition for the same measure. -/
theorem main_embedding :
    ∃ (ν : Measure Disk2) (G : ℂ × ℂ → ℂ) (u : ℂ × ℂ → ℝ), IsProbabilityMeasure ν ∧
      (∀ g A, hardy 2 g A →
        (∫⁻ z : Disk2, ‖g z.val‖ₑ ^ 2 ∂ν) ≤ ENNReal.ofReal (5532 * A^2)) ∧
      (∃ M, hardy 1 G M) ∧ harmonicTwo u ∧
      (∫⁻ z : Disk2, ‖G z.val‖ₑ ∂ν) = ⊤ ∧ (∫⁻ z : Disk2, ‖u z.val‖ₑ ^ 2 ∂ν) = ⊤ ∧
      G ∉ productSpace ∧
      ∀ C : ℝ, 0 < C → ∃ U : Set Torus, IsOpen U ∧
        ENNReal.ofReal C * volume U < ν {z | z.val ∈ carlesonTent U} := by
  obtain ⟨ν,G,u,hν,hG,emb,_,hbad,hw,hu,hu',hv,_⟩ := Review.theorem_one
  obtain ⟨B,hB⟩ := hG.2 1 (by norm_num) (by norm_num)
  refine ⟨ν,G,u,hν,fun g A hg => square_integral hg (emb g A hg),
    ⟨max B 0,hG.1,le_max_right _ _,?_⟩,⟨hu.1.1,hu.1.2.1,hu.1.2.2,?_⟩,?_,?_,hw,?_⟩
  · intro r hr
    simpa using (hB r hr).trans (le_max_left B 0)
  · simpa [Real.rpow_two] using hu.2 2 (by norm_num)
  · simpa using hbad 1 (by norm_num)
  · simpa [ENNReal.rpow_two] using hu' 2 (by norm_num)
  · intro C hC
    obtain ⟨U,hU,H⟩ := hv C hC
    exact ⟨U,hU,H.trans_le (measure_mono (centered_tents U))⟩
end V34
end

/-! ## BoxPacking -/

/-! The grid packing inequality is exactly the geometric one.
The rectangles are half-open in both variables. -/
noncomputable section
namespace Quilt
open MeasureTheory Finset
open scoped Classical

variable {i j r t m n : ℕ} {a b : Pair} {z k : ℕ × ℕ}

private theorem side_strict (r i : ℕ) :
    (i:ℝ)/(2:ℝ)^r < ((i:ℝ)+1)/(2:ℝ)^r :=
  div_lt_div_of_pos_right (by linarith) (by positivity)

private theorem side_nonempty (r i : ℕ) : (side 2 r i).Nonempty :=
  ⟨_,le_rfl,by simpa using side_strict r i⟩

private theorem side_depth (h : side 2 r i ⊆ side 2 t j) : t ≤ r := by
  simp only [side,Nat.cast_ofNat] at h
  obtain ⟨hl,hu⟩ := (Set.Ico_subset_Ico_iff (side_strict r i)).mp h
  have he := sub_le_sub hu hl
  rw [← sub_div,← sub_div,add_sub_cancel_left,add_sub_cancel_left] at he
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    ((one_div_le_one_div (by positivity) (by positivity)).mp he)

/-- A dyadic rectangle lies in another exactly when it is at least as
fine on each axis and has the prescribed ancestor in the dyadic grid. -/
theorem box_subset_iff : box 2 b k ⊆ box 2 a z ↔ Fits a b ∧ z = parent 2 a b k := by
  constructor
  · intro h
    have hh := (Set.prod_subset_prod_iff.mp h).resolve_right (not_or.mpr
      ⟨(side_nonempty _ _).ne_empty,(side_nonempty _ _).ne_empty⟩)
    have hf : Fits a b := by
      intro d
      cases d
      · exact side_depth hh.1
      · exact side_depth hh.2
    have hn : (box 2 b k).Nonempty := (side_nonempty _ _).prod (side_nonempty _ _)
    obtain ⟨x,hx⟩ := hn
    refine ⟨hf,?_⟩
    rw [← (mem_box.mp hx).2,cellAt_parent 2 hf,(mem_box.mp (h hx)).2]
  · rintro ⟨hf,rfl⟩ x hx
    obtain ⟨ht,rfl⟩ := mem_box.mp hx
    exact mem_box.mpr ⟨ht,(cellAt_parent 2 hf x).symm⟩

theorem dyadic_box (m : ℕ) (b : Pair) (k : ℕ × ℕ) :
    box (2^m) b k = box 2 (depths m b) k := by
  simp [box,side,depths,pow_mul]

/-- Every pair consisting of a path and a cell gives a distinct rectangle. -/
theorem box_injective (hm : 0 < m) (n : ℕ) :
    Set.InjOn (fun q : List Bool × (ℕ × ℕ) => box (2^m) (leaf n q.1) q.2)
      {q | q.1 ∈ paths n} := by
  rintro ⟨p,k⟩ hp ⟨q,z⟩ hq e
  change p ∈ paths n at hp
  change q ∈ paths n at hq
  change box (2^m) (leaf n p) k = box (2^m) (leaf n q) z at e
  rw [dyadic_box,dyadic_box] at e
  have ht := box_subset_iff.mp e.subset
  have hb := box_subset_iff.mp e.symm.subset
  have he : leaf n p false = leaf n q false :=
    Nat.eq_of_mul_eq_mul_left hm (le_antisymm (hb.1 false) (ht.1 false))
  have hpq := leaf_injective (mem_paths.mp hp) (mem_paths.mp hq) false he
  subst q
  exact Prod.ext rfl (by simpa [parent] using ht.2.symm)

theorem packed_iff_boxes (m n : ℕ) (s : List Bool → Finset (ℕ × ℕ)) :
    packed m n s ↔ ∀ (a : Pair) (z : ℕ × ℕ),
      (∑ p ∈ paths n, ∑ k ∈ (s p).filter (fun k => box (2^m) (leaf n p) k ⊆ box 2 a z),
        volume.real (box (2^m) (leaf n p) k)) ≤ volume.real (box 2 a z) := by
  unfold packed
  apply forall_congr'
  intro a
  apply forall_congr'
  intro z
  rw [box_area]
  refine iff_of_eq (congrArg (fun x : ℝ => x ≤ area 2 a) ?_)
  apply sum_congr rfl
  intro p _
  simp only [box_area,sum_const,nsmul_eq_mul]
  simp only [dyadic_box,box_subset_iff]
  by_cases h : Fits a (depths m (leaf n p)) <;> simp [h,mul_comm]

/-- The area estimate for literal containment in each dyadic rectangle Q.
It holds without restricting the indices to the unit square. -/
theorem box_packing {s : List Bool → Finset (ℕ × ℕ)} (h : packed m n s)
    (a : Pair) (z : ℕ × ℕ) :
    (∑ p ∈ paths n, ∑ k ∈ (s p).filter (fun k => box (2^m) (leaf n p) k ⊆ box 2 a z),
      volume.real (box (2^m) (leaf n p) k)) ≤ volume.real (box 2 a z) :=
  (packed_iff_boxes m n s).mp h a z

end Quilt
end

/-! ## DyadicReview -/

noncomputable section
namespace V34
open Quilt MeasureTheory Finset Bidisc.Merged
open scoped ENNReal Classical Bidisc.Angles
attribute [local instance] Real.fact_zero_lt_one

/-- Each address (p,k) specifies one rectangle. The sides have dyadic
depths m times the two preorder ranks of the corresponding leaf.
The last assertion records concentration on a single open tent. -/
theorem dyadic_family (n : ℕ) :
    ∃ (m : ℕ) (_ : 8 ≤ 2^m) (s : List Bool → Finset (ℕ × ℕ)),
      (∀ p ∈ paths n, s p ⊆ cells (2^m) (leaf n p)) ∧
      Set.InjOn (fun q : List Bool × (ℕ × ℕ) => box (2^m) (leaf n q.1) q.2)
        {q | q.1 ∈ paths n} ∧
      (∀ p ∈ paths n, ∀ k ∈ s p, volume.real (box (2^m) (leaf n p) k) =
        (((2^m:ℕ):ℝ)^(size (n+1)+n))⁻¹) ∧
      (∑ p ∈ paths n, ∑ k ∈ s p, volume.real (box (2^m) (leaf n p) k)) = 1 ∧
      (∀ (a : Pair) (z : ℕ × ℕ),
        (∑ p ∈ paths n, ∑ k ∈ (s p).filter (fun k => box (2^m) (leaf n p) k ⊆ box 2 a z),
          volume.real (box (2^m) (leaf n p) k)) ≤ volume.real (box 2 a z)) ∧
      volume.real (⋃ p ∈ paths n, ⋃ z ∈ s p, box (2^m) (leaf n p) z) ≤ 4 / ((n:ℝ)+4) ∧
      IsProbabilityMeasure (diracFamily (2^m) n s) ∧
      (∀ g A, Review.hardy 2 g A →
        (∫⁻ z, ENNReal.ofReal (‖g z.val‖^2) ∂diracFamily (2^m) n s) ≤
          ENNReal.ofReal (8608 * A^2)) ∧
      (∃ U : Set Bidisc.Angles.Pair, IsOpen U ∧ volume U ≤ ENNReal.ofReal (5/((n:ℝ)+4)) ∧
        diracFamily (2^m) n s {p | p.val ∈ carlesonTent U} = 1) := by
  obtain ⟨m,hm,s,hs,he,hM,hp,hu,hν,_,hb,ht⟩ := dyadic_tents n
  have hm' : 0 < m := Nat.pos_of_ne_zero (by intro e; subst m; norm_num at hm)
  refine ⟨m,hm,s,hs,box_injective hm' n,he,?_,box_packing hp,hu,hν,hb,ht⟩
  simpa only [box_area,sum_const,nsmul_eq_mul,mul_comm] using hM

end V34
end

/-! ## StripLimit -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

theorem strip_limsup {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    limsup (fun N => volume.real (strips n N δ)) atTop ≤
      (Real.log 2 + 1) / Real.log (2/δ) := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  apply not_le.mpr hb'
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _
    (x := 0) (Eventually.of_forall (fun _ => measureReal_nonneg)))
    ((strip_area hn hd hd' hb).mono (fun _ he => he.le))

end Bidisc.Merged
end

/-! ## BoundarySquare -/

/-! Section 3, Lemma 3.2. The operator bound is read on the boundary using
the Fourier coefficients of an arbitrary Hardy function. The sum uses the
paper's indices a and b = n + 1 - a. The function B in BidiscCheck starts
at index 0, so B n N z (a - 1) is the paper's B_a(z). -/
noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Finset
open scoped InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def rectangularSum (s t : ℕ) (c : ℕ → ℕ → ℂ) (x : Pair) : ℂ :=
  ∑ i ∈ range s, ∑ j ∈ range t, c i j * (phase (x true)^i * phase (x false)^j)

private theorem boundary_sum (s t : ℕ) (c : ℕ → ℕ → ℂ) :
    ∀ᵐ x, onT (poly (axis true) (axis false) (basis 0 0) (range s) (range t) c) x =
      rectangularSum s t c x := by
  have E (i : ℕ) : ∀ᵐ x, onT (∑ j ∈ range t, c i j • basis i j) x =
      ∑ j ∈ range t, c i j * (phase (x true)^i * phase (x false)^j) := by
    filter_upwards [torus_reads.sum (range t) (fun j => c i j • basis i j),
      (eventually_all_finset (range t)).mpr (fun j _ =>
        (torus_reads.scale (c i j) (basis i j)).and (torus_reads.mono i j))] with x he ha
    rw [he]
    exact sum_congr rfl fun j hj => by rw [(ha j hj).1,(ha j hj).2]; rfl
  filter_upwards [torus_reads.sum (range s) (fun i => ∑ j ∈ range t, c i j • basis i j),
    (eventually_all_finset (range s)).mpr (fun i _ => E i)] with x he ha
  simp only [poly,plane,mon_w,mon_z,zero_add]
  exact he.trans (sum_congr rfl ha)

/-- Finite Fourier coefficient version of the projected square estimate. -/
theorem square_coefficients {n : ℕ} (hn : 0 < n) :
    ∀ᶠ N : ℕ in atTop, ∀ c : ℕ → ℕ → ℂ,
      (∑ a ∈ Icc 1 n, ∫ x : Pair,
        ‖K n (B n N (phase (x true)) (a-1)) (B n N (phase (x false)) (n-a)) *
          rectangularSum (N^a) (N^(n+1-a)) c x‖^2) ≤
        2760 * ∑ i ∈ range (N^n), ∑ j ∈ range (N^n), ‖c i j‖^2 := by
  filter_upwards [projected_square _ _ _ hn actual_axes] with N hN
  intro c
  apply le_of_eq_of_le _ (hN c)
  refine sum_bij' (fun a _ => a-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have h := mem_Icc.mp ha
    change a-1 ∈ range n
    exact mem_range.mpr (by omega)
  · intro i hi
    have h := mem_range.mp hi
    change i+1 ∈ Icc 1 n
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro a ha
    exact Nat.sub_add_cancel (mem_Icc.mp ha).1
  · intro i _
    exact Nat.add_sub_cancel i 1
  · intro a ha
    have h := (mem_Icc.mp ha).1
    rw [Nat.sub_add_cancel h, show n-1-(a-1) = n-a by omega,
      show n-(a-1) = n+1-a by omega, norm_sq_T]
    apply integral_congr_ae
    filter_upwards [torus_reads.rect hn N (a-1) (n-a)
      (poly (axis true) (axis false) (basis 0 0) (range (N^a)) (range (N^(n+1-a))) c),
      boundary_sum (N^a) (N^(n+1-a)) c] with x he hf
    rw [he,hf]
    rfl

private theorem coefficient_bound (m : ℕ) (f : H2) :
    (∑ i ∈ range m, ∑ j ∈ range m, ‖⟪basis i j, f⟫_ℂ‖^2) ≤ ‖f‖^2 := by
  let c (i j : ℕ) := ⟪basis i j,f⟫_ℂ
  let p := polynomial m c
  have hp : ‖p‖^2 = ∑ i ∈ range m, ∑ j ∈ range m, ‖c i j‖^2 :=
    poly_norm _ _ _ actual_axes _ _ _
  have he : ⟪p,f⟫_ℂ = ((‖p‖^2:ℝ):ℂ) := by
    rw [hp]
    unfold p
    simp only [polynomial_eq,sum_inner,inner_smul_left,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold c
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hi := norm_inner_le_norm (𝕜 := ℂ) p f
  rw [he,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hi
  refine hp.symm.le.trans ?_
  nlinarith only [hi,sq_nonneg (‖p‖-‖f‖)]

/-- The projected square estimate of Lemma 3.2 for every f in H². -/
theorem boundary_square {n : ℕ} (hn : 0 < n) :
    ∀ᶠ N : ℕ in atTop, ∀ f : H2,
      (∑ a ∈ Icc 1 n, ∫ x : Pair,
        ‖K n (B n N (phase (x true)) (a-1)) (B n N (phase (x false)) (n-a)) *
          rectangularSum (N^a) (N^(n+1-a)) (fun i j => ⟪basis i j,f⟫_ℂ) x‖^2) ≤
        2760 * ‖f‖^2 := by
  filter_upwards [square_coefficients hn] with N H
  intro f
  exact (H _).trans (mul_le_mul_of_nonneg_left (coefficient_bound (N^n) f) (by norm_num))

end Bidisc.Merged
end

/-! ## GeneralWeights -/

/-! The weights in the tree estimate may be different at every vertex,
including the root. Only their degree bound and constant term are shared. -/
noncomputable section
namespace Bidisc.General
open Quilt Quilt.Ordered Quilt.Transfer Finset AddCircle UnitAddTorus
open Bidisc.Weights (anc mem_anc anc_card anc_subset)
open scoped ComplexConjugate Classical

variable {n : ℕ}

structure Weight (n : ℕ) where
  D : ℕ
  p : Vertex n → UnitAddCircle → ℝ
  bounds : ∀ v t, p v t ∈ Set.Icc (0:ℝ) 1
  c : Vertex n → ℤ → ℂ
  c_zero : ∀ v, c v 0 = 1/2
  c_vanish : ∀ v j, (D:ℤ) < |j| → c v j = 0
  expand : ∀ v t, (p v t : ℂ) = ∑ j ∈ Icc (-(D:ℤ)) D, c v j * fourier j t

namespace Weight
variable (P : Weight n)
private theorem pref_compare {u v w : Path} (h : u <+: w) (g : v <+: w)
    (e : u.length ≤ v.length) : u <+: v := by
  rw [List.prefix_iff_eq_take]
  conv_rhs => rhs; rw [List.prefix_iff_eq_take.mp g]
  rw [List.take_take,min_eq_left e]
  exact List.prefix_iff_eq_take.mp h

def factor (u : Path) (v : Vertex n) (t : UnitAddCircle) : ℝ :=
  if v ∈ anc n u then P.p v t else 1

def cfactor (u : Path) (v : Vertex n) (j : ℤ) : ℂ :=
  if v ∈ anc n u then P.c v j
  else if j=0 then 1 else 0

def W (u : Path) (z : UnitAddTorus (Vertex n)) : ℝ := ∏ v, P.factor u v (z v)
def coeff (u : Path) (a : A n) : ℂ := ∏ v, P.cfactor u v (a v)
def sup (u : Path) : Finset (A n) :=
  (B n P.D).filter (fun a => P.coeff u a ≠ 0)

theorem bounds_W (u : Path) (z : UnitAddTorus (Vertex n)) :
    0 ≤ P.W u z ∧ P.W u z ≤ 1 := by
  have H (v : Vertex n) : P.factor u v (z v) ∈ Set.Icc (0:ℝ) 1 := by
    unfold factor
    split_ifs <;> first | exact P.bounds _ _ | norm_num
  exact ⟨prod_nonneg (fun v _ => (H v).1),prod_le_one (fun v _ => (H v).1) (fun v _ => (H v).2)⟩

theorem sup_spec (u : Path) (a : A n) (ha : a ∈ P.sup u) :
    a ∈ B n P.D ∧ ∀ v, ¬ ((v : Vertex n).val <+: u ∧ v.val ≠ u) → a v = 0 := by
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  refine ⟨ha,fun v hv => ?_⟩
  by_contra ht
  apply hc
  exact prod_eq_zero (mem_univ v) (by simp [cfactor,hv,ht])

theorem coeff_zero (u : Path) (a : A n) (ha : a ∉ P.sup u) : P.coeff u a = 0 := by
  by_cases hb : a ∈ B n P.D
  · simpa [sup,hb] using ha
  · rw [mem_B] at hb
    push_neg at hb
    obtain ⟨v,hv⟩ := hb
    have hn : a v ≠ 0 := by intro h; rw [h, abs_zero] at hv; omega
    apply prod_eq_zero (mem_univ v)
    unfold cfactor
    split_ifs <;> try contradiction
    all_goals try rfl
    exact P.c_vanish v _ hv

theorem expand_factor (u : Path) (v : Vertex n) (t : UnitAddCircle) :
    (P.factor u v t : ℂ) = ∑ j ∈ Icc (-(P.D:ℤ)) P.D, P.cfactor u v j * fourier j t := by
  unfold factor cfactor
  by_cases h : v ∈ anc n u
  · simp only [if_pos h]
    exact P.expand v t
  · simp only [if_neg h,ite_mul,zero_mul,sum_ite_eq']
    simp only [mem_Icc,neg_nonpos,Nat.cast_nonneg,and_self,if_true,fourier_zero,mul_one]
    norm_num

theorem expand_W (u : Path) (z : UnitAddTorus (Vertex n)) :
    (P.W u z : ℂ) = ∑ a ∈ P.sup u, P.coeff u a * mFourier a z := by
  have e := sum_subset (filter_subset (fun a => P.coeff u a ≠ 0) (B n P.D))
    (f := fun a => P.coeff u a * mFourier a z)
    (fun a _ h => by dsimp only; rw [P.coeff_zero u a h,zero_mul])
  rw [sup,e,W,Complex.ofReal_prod]
  simp only [P.expand_factor,coeff,mFourier,ContinuousMap.coe_mk,← prod_mul_distrib]
  exact (sum_prod_piFinset _ (fun v j => P.cfactor u v j * fourier j (z v))).symm

theorem compress_coeff {u v : Path} (hv : v.length ≤ n) (hu : u <+: v) (d : A n)
    (hd : ∀ w : Vertex n, u <+: w.val → w.val <+: v → w.val ≠ v → d w = 0) :
    P.coeff v d = (1/2:ℂ) ^ (v.length - u.length) * P.coeff u d := by
  let s := anc n v \ anc n u
  have hc : s.card = v.length - u.length := by
    unfold s
    rw [card_sdiff (anc_subset hu),anc_card v (by omega),anc_card u
      (by have := hu.length_le; omega)]
  have he (w : Vertex n) : P.cfactor v w (d w) =
      (if w ∈ s then (1/2:ℂ) else 1) * P.cfactor u w (d w) := by
    by_cases hw : w ∈ anc n v
    · by_cases hg : w ∈ anc n u
      · have hh : w ∉ s := by simp only [s,mem_sdiff,hg,not_true_eq_false,and_false,not_false_eq_true]
        rw [if_neg hh,one_mul,cfactor,cfactor,if_pos hg,if_pos hw]
      · have hs : w ∈ s := mem_sdiff.mpr ⟨hw,hg⟩
        obtain ⟨hp,hq⟩ := mem_anc.mp hw
        have hle : u.length ≤ w.val.length := by
          by_contra! e
          exact hg (mem_anc.mpr ⟨pref_compare hp hu e.le,fun h => e.ne (congrArg List.length h)⟩)
        have h0 := hd w (pref_compare hu hp hle) hp hq
        rw [if_pos hs,cfactor,cfactor,if_neg hg,if_pos hw,h0,P.c_zero w]
        simp
    · have h' : w ∉ anc n u := fun h => hw (anc_subset hu h)
      have hh : w ∉ s := fun h => hw (mem_sdiff.mp h).1
      rw [if_neg hh,one_mul,cfactor,cfactor,if_neg h',if_neg hw]
  unfold coeff
  simp_rw [he,prod_mul_distrib]
  rw [← prod_filter,show univ.filter (fun w => w ∈ s) = s from by ext; simp,prod_const,hc]

abbrev phases := Bidisc.Weights.Weight.phases

theorem expand_pull (u : Path) (N : ℕ) (z w : UnitAddCircle) :
    (P.W u (phases n N z w) : ℂ) = ∑ a ∈ P.sup u, P.coeff u a *
        (fourier (Φ N a).1 z * fourier (Φ N a).2 w) := by
  simp only [P.expand_W,phases,Bidisc.Weights.Weight.pull_char]

theorem W_eq_prod (u : Path) (z : UnitAddTorus (Vertex n)) :
    P.W u z = ∏ v ∈ anc n u, P.p v (z v) := by
  rw [← show univ.filter (fun v => v ∈ anc n u) = anc n u by ext; simp,prod_filter]
  rfl

end Weight
end Bidisc.General
end

/-! ## GeneralGrid -/

noncomputable section
namespace Bidisc.General
open Quilt Quilt.Ordered Quilt.Transfer Finset AddCircle UnitAddTorus Bidisc.Sampling
open Bidisc.Weights (X grid μ χ χ_sub χ_mean)
open scoped ComplexConjugate Classical
variable {n k r : ℕ}
namespace Weight
variable (P : Weight n)

/-- Exactness of midpoint quadrature at all the needed frequencies. -/
theorem moment_grid (hk : 2*r + P.D < k) (u : Path) (a : A n) (ha : a ∈ B n r)
    (b : A n) (hb : b ∈ B n r) :
    Quilt.Ordered.moment (μ n k) (fun u (z : X n k) => P.W u (grid z)) χ u a b = P.coeff u (b-a) := by
  have h (d : A n) (hd : d ∈ P.sup u) :
      (μ n k:ℂ) * ∑ z : X n k, P.coeff u d * χ d z * (χ a z * conj (χ b z)) =
        if d=b-a then P.coeff u d else 0 := by
    have e (z : X n k) : χ d z * (χ a z * conj (χ b z)) = χ (d+(a-b)) z := by
      rw [χ_sub]
      exact mFourier_add.symm
    have hbound (v) : |(d+(a-b)) v| < (k:ℤ) := by
      have ea := abs_le.mp (mem_B.mp ha v)
      have eb := abs_le.mp (mem_B.mp hb v)
      have ed := abs_le.mp (mem_B.mp (P.sup_spec u d hd).1 v)
      rw [Pi.add_apply,Pi.sub_apply,abs_lt]
      omega
    simp_rw [mul_assoc (P.coeff u d) (χ d _),e,← mul_sum]
    rw [mul_left_comm,χ_mean (by omega) _ hbound]
    simp only [
      show d+(a-b)=0 ↔ d=b-a by rw [← neg_sub b a, ← sub_eq_add_neg,sub_eq_zero] ]
    simp [mul_ite]
  unfold Quilt.Ordered.moment
  simp only [P.expand_W,sum_mul]
  rw [sum_comm,mul_sum]
  refine Eq.trans (sum_congr rfl h) ?_
  rw [sum_ite_eq']
  split_ifs with hd
  · rfl
  · exact (P.coeff_zero u _ hd).symm

theorem compression_grid (hk : 2*r + P.D < k) (t : A n) :
    Compression (μ n k) (fun u (z : X n k) => P.W u (grid z)) χ (B n r)
      (fun a v => a v - t v) := by
  intro u v hv hu a ha b hb hd
  rw [P.moment_grid hk v a ha b hb,P.moment_grid hk u a ha b hb]
  push_cast
  apply P.compress_coeff hv hu
  intro w h₁ h₂ h₃
  have ew := hd w h₁ h₂ h₃
  change a w - t w = b w - t w at ew
  rw [Pi.sub_apply]
  omega
end Weight
end Bidisc.General
end

/-! ## GeneralTransfer -/

/-! Transfer for arbitrary independent vertex weights. -/
noncomputable section
namespace Quilt.GeneralTransfer
open Finset Ordered Transfer Bidisc.Weights Bidisc.Sampling
open scoped Classical ComplexConjugate

variable {n N R k : ℕ}

theorem ordered_grid (P : Bidisc.General.Weight n) (L : Finset Ordered.Path)
    (hL : ∀ l ∈ L, l.length = n) (hk : 2*R + P.D < k) :
    OrderedBound (μ n k) (fun u (z : X n k) => P.W u (Bidisc.Weights.grid z)) χ L R := by
  intro s hs α β hα hβ hγ he F
  have ho : Ortho (μ n k) (χ (n:=n) (k:=k)) R :=
    Bidisc.Weights.orthogonal (by omega)
  refine ordered n s α β L _ _ _ hL (μ_nonneg _ _) (fun u _ z => P.bounds_W u _)
    ?_ ?_ hα hβ hγ F
  · intro t ht f
    exact (parseval (μ n k) χ t f (fun a ha b hb => ho _ (hs (ht ha)) _ (hs (ht hb)))).le
  intro u v hv huv a ha b hb h
  exact P.compression_grid hk 0 u v hv huv a (hs ha) b (hs hb)
    (fun z hz h' h'' => congrArg (fun r : ℤ => r - 0) (he a ha b hb z (h z hz h' h'')))

theorem transferred (P : Bidisc.General.Weight n) (L : Finset Ordered.Path)
    (hL : ∀ l ∈ L, l.length = n) (hl : Large n (radius n P.D+P.D) N)
    (S T : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℂ) (hS : ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hf : ∀ p ∉ S, f p = 0) :
    ∑ l ∈ L, ∑ p ∈ T, ‖conv N P.sup P.coeff f l p‖^2 ≤
      260 * ∑ p ∈ S, ‖f p‖^2 := by
  let k := 2*(radius n P.D+P.D)+P.D+1
  have hk : 2*(radius n P.D+P.D)+P.D < k := by unfold k; omega
  exact transfer hl le_rfl hL (μ_nonneg n k)
    (Bidisc.Weights.orthogonal (by omega)) (fun l _ _ => P.bounds_W l _)
    (fun l _ a ha => (P.sup_spec l a ha).1) (fun l _ => P.coeff_zero l)
    (fun l _ => P.moment_grid hk l) (ordered_grid P L hL hk) S T f hS hf

theorem coefficients (P : Bidisc.General.Weight n) (hl : Large n (radius n P.D+P.D) N) :
    CoefficientBound (paths n) (x n) (y n) (Φ (n:=n) N) P.sup P.coeff N 260 := by
  intro S T f hs hf
  have ht := transferred P (paths n) (fun _ h => mem_paths.mp h) hl S T f hs hf
  refine le_trans (le_of_eq ?_) ht
  simp only [convolution, Bidisc.Sampling.shifted, cutoff, Nat.cast_pow, conv, rect]

theorem width (P : Bidisc.General.Weight n) (hl : Large n (radius n P.D+P.D) N) :
    ∀ l ∈ paths n, ∀ d ∈ P.sup l,
      16 * |(Φ N d).1| < ((N^(x n l):ℕ):ℤ) ∧
      16 * |(Φ N d).2| < ((N^(y n l):ℕ):ℤ) := by
  intro l h d hd
  obtain ⟨ha,hb⟩ := P.sup_spec _ d hd
  have hs := Transfer.spectrum hl (mem_paths.mp h).le d (B_mono (Nat.le_add_left _ _) ha) hb
  simpa only [Nat.cast_pow] using hs

/-- The threshold is uniform over all families of degree at most D. -/
theorem eventually_uniform (n D : ℕ) :
    ∀ᶠ N in Filter.atTop, ∀ P : Bidisc.General.Weight n, P.D ≤ D →
      Large n (radius n P.D+P.D) N := by
  filter_upwards [eventually_large n (radius n D+D)] with N hN
  intro P hP
  have hr : radius n P.D + P.D ≤ radius n D + D :=
    Nat.add_le_add (Nat.mul_le_mul_left _ hP) hP
  exact ⟨hN.1, lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)) hN.2⟩

end Quilt.GeneralTransfer
end

/-! ## TreeProject -/

noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def project (s t m : ℕ) (c : ℕ → ℕ → ℂ) (x : Pair) : ℂ :=
  series m (fun a b => ((low s a * low t b : ℝ):ℂ) * c a b) (rot true x) (rot false x)

end Bidisc.Sampling
end

/-! ## TreeProjected -/

/-! Parseval converts the finite convolution bound to the projected integral. -/
noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
open Quilt Quilt.Transfer Bidisc.General

variable {n N : ℕ}

theorem torus_parseval (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
    (∫ x : Angles.Pair, ‖∑ p ∈ s, c p * mode (x true) (x false) p‖^2) = ∑ p ∈ s, ‖c p‖^2 := by
  let j (p : ℤ × ℤ) (b : Bool) := if b then p.1 else p.2
  have hj : Function.Injective j := by
    intro p q e
    exact Prod.ext (by simpa [j] using congrFun e true) (by simpa [j] using congrFun e false)
  let F : C(Angles.Pair,ℂ) := ∑ p ∈ s, c p • mFourier (j p)
  have he (x : Angles.Pair) : F x = ∑ p ∈ s, c p * mode (x true) (x false) p := by
    simp [F,ContinuousMap.sum_apply,mFourier,Fintype.prod_bool,j,mode]
  have h := (orthonormal_mFourier.comp j hj).inner_sum c c s
  have h' : ⟪(ContinuousMap.toLp 2 volume ℂ) F,(ContinuousMap.toLp 2 volume ℂ) F⟫_ℂ =
      ∑ p ∈ s, conj (c p) * c p := by
    simp only [F,map_sum,map_smul]
    exact h
  rw [MeasureTheory.ContinuousMap.inner_toLp] at h'
  apply Complex.ofReal_injective
  simpa only [he,Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,
    Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_sum] using h'

theorem project_shape (s t m : ℕ) (c : ℕ → ℕ → ℂ) (z : Angles.Pair) :
    project s t m c z =
    ∑ p ∈ (square m).filter (cutoff s t), extend m c p * mode (z true) (z false) p := by
  rw [sum_filter,square,sum_image freq_inj.injOn,project,series]
  conv_lhs => rw [← sum_product' (range m) (range m)]
  apply sum_congr rfl
  intro p hp
  rw [extend_freq m c p hp]
  have h : cutoff s t (freq p) ↔ 8*p.1 < s ∧ 8*p.2 < t := by
    unfold cutoff freq
    dsimp
    omega
  have he (a : UnitAddCircle) (i : ℕ) : fourier (i:ℤ) a = phase a ^ i := by
    rw [fourier_apply,natCast_zsmul]
    exact phase_multiple a i
  rw [if_congr h rfl rfl]
  by_cases ha : 8*p.1 < s <;> by_cases hb : 8*p.2 < t <;>
    simp [low,ha,hb,rot,mode,freq,he]

def W (P : Weight n) (N : ℕ) (ℓ : List Bool) (x : Angles.Pair) : ℝ :=
  P.W ℓ (Weight.phases n N (x true) (x false))

theorem W_bounds (P : Weight n) (N : ℕ) (ℓ : List Bool) (x : Angles.Pair) :
    W P N ℓ x ∈ Set.Icc (0:ℝ) 1 := P.bounds_W _ _

theorem W_continuous (P : Weight n) (N : ℕ) (ℓ : List Bool) : Continuous (W P N ℓ) := by
  have h : Continuous (fun z : Angles.Pair => (W P N ℓ z : ℂ)) := by
    simp only [W,P.expand_pull]
    exact continuous_finset_sum _ fun _ _ => continuous_const.mul
      (((fourier _).continuous.comp (continuous_apply true)).mul
        ((fourier _).continuous.comp (continuous_apply false)))
  exact Complex.continuous_re.comp h

theorem project_product (P : Weight n) (N : ℕ) (l : List Bool) (s t m : ℕ)
    (c : ℕ → ℕ → ℂ) (z : Angles.Pair) :
    (W P N l z : ℂ) * project s t m c z =
      ∑ p ∈ Sampling.spectrum (Φ N) (P.sup l) s t m,
        convolution (Φ N) (P.sup l) (P.coeff l) s t (extend m c) p * mode (z true) (z false) p := by
  rw [W,P.expand_pull,project_shape,sum_mul]
  simp only [convolution,sum_mul]
  rw [sum_comm (s := Sampling.spectrum (Φ N) (P.sup l) s t m)]
  apply sum_congr rfl
  intro d hd
  let T := ((square m).filter (cutoff s t)).image (fun x => x + Φ N d)
  have ht : T ⊆ Sampling.spectrum (Φ N) (P.sup l) s t m :=
    fun p hp => mem_biUnion.mpr ⟨d,hd,hp⟩
  rw [← sum_subset ht]
  · rw [mul_sum]
    unfold T
    rw [sum_image (fun _ _ _ _ h => add_right_cancel h)]
    apply sum_congr rfl
    intro p hp
    rw [add_sub_cancel_right,shifted,if_pos (mem_filter.mp hp).2,mode_add]
    unfold mode
    ring
  · intro p _ hp
    have h : shifted s t (extend m c) (p-Φ N d) = 0 := by
      unfold shifted
      split
      · rename_i h
        apply extend_zero
        intro he
        exact hp (mem_image.mpr ⟨_,mem_filter.mpr ⟨he,h⟩,sub_add_cancel _ _⟩)
      · rfl
    rw [h,mul_zero,zero_mul]

theorem projected (P : Weight n) (hl : Large n (Transfer.radius n P.D+P.D) N)
    (m : ℕ) (c : ℕ → ℕ → ℂ) :
    ∑ ℓ ∈ paths n, (∫ z, W P N ℓ z ^ 2 * ‖project (N^(x n ℓ)) (N^(y n ℓ)) m c z‖^2) ≤
      260 * mass m c := by
  let T := (paths n).biUnion fun l =>
    Sampling.spectrum (Φ N) (P.sup l) (N^(x n l)) (N^(y n l)) m
  have hc := GeneralTransfer.coefficients P hl (square m) T (extend m c)
    square_nonneg (extend_zero m c)
  rw [extend_mass] at hc
  refine le_trans (sum_le_sum ?_) hc
  intro l hl'
  have he (z : Angles.Pair) (s t : ℕ) :
      W P N l z ^ 2 * ‖project s t m c z‖^2 =
      ‖(W P N l z:ℂ) * project s t m c z‖^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simp_rw [he,project_product]
  rw [torus_parseval]
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => mem_biUnion.mpr ⟨l,hl',hp⟩)
    (fun _ _ _ => sq_nonneg _)

end Bidisc.Sampling
end

/-! ## GeneralFamily -/

/-! A trigonometric polynomial of degree at most D is specified by its
finite Fourier expansion. No input is required at the leaves. -/
noncomputable section
namespace Bidisc.General
open Quilt Quilt.Ordered Finset AddCircle UnitAddTorus Bidisc.Angles MeasureTheory
open Bidisc.Weights (anc mem_anc)
open scoped Classical
attribute [local instance] Real.fact_zero_lt_one

variable {n D : ℕ}

structure Family (n D : ℕ) where
  p : Vertex n → UnitAddCircle → ℝ
  bounds : ∀ v, v.val.length < n → ∀ t, p v t ∈ Set.Icc (0:ℝ) 1
  mean : ∀ v, v.val.length < n → (∫ t, p v t) = 1/2
  expand : ∀ v, v.val.length < n → ∃ c : ℤ → ℂ, ∀ t, (p v t : ℂ) =
    ∑ j ∈ Icc (-(D:ℤ)) D, c j * fourier j t

namespace Weight

/-- Truncate the coefficients outside the stated interval and identify the
zero coefficient using the given mean. -/
def ofExpansion (D : ℕ) (p : Vertex n → UnitAddCircle → ℝ)
    (bounds : ∀ v t, p v t ∈ Set.Icc (0:ℝ) 1)
    (mean : ∀ v, (∫ t, p v t) = 1/2)
    (c : Vertex n → ℤ → ℂ)
    (expand : ∀ v t, (p v t : ℂ) = ∑ j ∈ Icc (-(D:ℤ)) D, c v j * fourier j t) :
    Weight n where
  D := D
  p := p
  bounds := bounds
  c v j := if |j| ≤ (D:ℤ) then c v j else 0
  c_vanish _ _ h := if_neg (not_le.mpr h)
  expand v t := by
    rw [expand]
    exact sum_congr rfl fun j hj => by rw [if_pos (abs_le.mpr (mem_Icc.mp hj))]
  c_zero v := by
    have e (j : ℤ) : (∫ t : UnitAddCircle, fourier j t) = if j=0 then 1 else 0 := by
      have H := orthonormal_iff_ite.mp (orthonormal_fourier (T := 1)) 0 j
      rw [ContinuousMap.inner_toLp (@haarAddCircle 1 _) (fourier 0) (fourier j)] at H
      simpa only [fourier_zero,map_one,mul_one,eq_comm (a := (0 : ℤ))] using H
    have hm := integral_complex_ofReal (μ := volume) (f := p v)
    rw [mean] at hm
    simp_rw [expand] at hm
    rw [integral_finset_sum _ (fun j _ => int_cont (by fun_prop))] at hm
    simp only [integral_const_mul,e,mul_ite,mul_one,mul_zero] at hm
    simpa using hm

variable (P : Weight n)
@[fun_prop] theorem continuous_p (v : Vertex n) : Continuous (P.p v) := by
  have he : P.p v = fun t =>
      (∑ j ∈ Icc (-(P.D:ℤ)) P.D, P.c v j * fourier j t).re := by
    ext t
    rw [← P.expand,Complex.ofReal_re]
  rw [he]
  fun_prop

@[fun_prop] theorem continuous_W (u : Path) : Continuous (P.W u) := by
  have he : P.W u = fun z => ∏ v ∈ anc n u, P.p v (z v) := funext (P.W_eq_prod u)
  rw [he]
  exact continuous_finset_prod _ (fun v _ => (P.continuous_p v).comp (continuous_apply v))

theorem continuous_pull (u : Path) (N : ℕ) :
    Continuous (fun t : Bidisc.Angles.Pair => P.W u (phases n N (t true) (t false))) := by
  apply (P.continuous_W _).comp
  apply continuous_pi
  intro v
  simp only [phases, Bidisc.Weights.Weight.phases]
  fun_prop

end Weight

namespace Family
variable (F : Family n D)

private def extend (v : Vertex n) (t : UnitAddCircle) :=
  if v.val.length < n then F.p v t else 1/2

private theorem extended_expansion (v : Vertex n) :
    ∃ c : ℤ → ℂ, ∀ t, (F.extend v t : ℂ) =
      ∑ j ∈ Icc (-(D:ℤ)) D, c j * fourier j t := by
  by_cases hv : v.val.length < n
  · simpa only [extend,if_pos hv] using F.expand v hv
  · refine ⟨fun j => if j=0 then 1/2 else 0,fun t => ?_⟩
    simp only [extend,if_neg hv,ite_mul,zero_mul,sum_ite_eq']
    simp only [mem_Icc,neg_nonpos,Nat.cast_nonneg,and_self,if_true,fourier_zero,mul_one]
    norm_num

def weight : Weight n :=
  Weight.ofExpansion D F.extend
    (by intro v t; unfold extend; split; exact F.bounds _ ‹_› t; norm_num)
    (by
      intro v
      by_cases hv : v.val.length < n
      · simpa only [extend,if_pos hv] using F.mean v hv
      · simp [extend,hv,integral_const])
    (fun v => (F.extended_expansion v).choose)
    (fun v => (F.extended_expansion v).choose_spec)

@[simp] theorem weight_D : F.weight.D = D := rfl

theorem weight_W (u : Path) (hu : u.length = n) (z : UnitAddTorus (Vertex n)) :
    F.weight.W u z = ∏ v ∈ anc n u, F.p v (z v) := by
  rw [Weight.W_eq_prod]
  apply prod_congr rfl
  intro v hv
  obtain ⟨hp,hq⟩ := mem_anc.mp hv
  have h : v.val.length < n := by
    refine lt_of_lt_of_eq ?_ hu
    exact lt_of_not_ge (fun e => hq (hp.eq_of_length_le e))
  exact if_pos h

end Family
end Bidisc.General
end

/-! ## TreeDecay -/

noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

def shrink (N i : ℕ) (θ : ℝ) := (rho N i) ^ θ

theorem shrink_eq (N i : ℕ) (θ : ℝ) : shrink N i θ = Real.exp (-θ / (N:ℝ)^i) := by
  rw [shrink,rho,← Real.exp_mul]
  congr 1
  ring

theorem shrink_pow (N i a : ℕ) (θ : ℝ) :
    shrink N i θ ^ a = Real.exp (- (θ * (a:ℝ)/(N:ℝ)^i)) := by
  rw [shrink_eq,← Real.exp_nat_mul]
  congr 1
  ring

theorem shrink_mem {N : ℕ} (hN : 0 < N) (i : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (1/4:ℝ) 2) :
    shrink N i θ ∈ Set.Ioo (0:ℝ) 1 := by
  rw [shrink_eq]
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by linarith [hθ.1]) (by positivity))⟩

private theorem decay_error {N : ℕ} (hN : 8 ≤ N) (i a : ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (1/4:ℝ) 2) :
    |shrink N (i+1) θ ^ a - low (N^(i+1)) a| ≤ 4/(N:ℝ) +
    (cutMultiplier N (i+2) a - cutMultiplier N i a) := by
  have hn : 0 < N := by omega
  have hn' : 0 < (N:ℝ) := by positivity
  have hr := shrink_mem hn (i+1) hθ
  have hl := low_mem (N^(i+1)) a
  have hp := pow_nonneg hr.1.le a
  have hq := pow_le_one₀ hr.1.le hr.2.le (n := a)
  have hi : N^i ≤ N^(i+1) := Nat.pow_le_pow_right hn (by omega)
  have hj : N^(i+1) ≤ N^(i+2) := Nat.pow_le_pow_right hn (by omega)
  by_cases hu : a < N^i
  · have hh : 8*a < N^(i+1) := by
      rw [pow_succ,mul_comm (N^i)]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hu (by norm_num)) (Nat.mul_le_mul_right _ hN)
    rw [low,if_pos hh,cutMultiplier,if_pos (hu.trans_le (hi.trans hj)),cutMultiplier,if_pos hu,
      sub_self,add_zero,abs_of_nonpos (sub_nonpos.mpr hq),shrink_pow]
    have hd : θ * (a:ℝ)/(N:ℝ)^(i+1) ≤ 4 / (N:ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn',pow_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith [hθ.2]) (by exact_mod_cast hu.le) (by positivity)
          (by norm_num)) hn'.le
    linarith [Real.add_one_le_exp (-(θ * (a:ℝ)/(N:ℝ)^(i+1)))]
  by_cases hv : a < N^(i+2)
  · rw [cutMultiplier,if_pos hv,cutMultiplier,if_neg hu]
    exact abs_le.mpr ⟨by linarith [hl.2,(show 0 ≤ 4 / (N:ℝ) by positivity)],
      by linarith [hl.1,(show 0 ≤ 4 / (N:ℝ) by positivity)]⟩
  rw [low,if_neg (by omega),sub_zero,abs_of_nonneg hp,cutMultiplier,if_neg hv,cutMultiplier,if_neg hu,
    sub_zero,add_zero,shrink_pow,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) hn']
  have hc : (N:ℝ) / 4 ≤ θ * (a:ℝ)/(N:ℝ)^(i+1) := by
    rw [le_div_iff₀ (by positivity),show (N:ℝ) / 4 * (N:ℝ)^(i+1) =
      1/4 * (N:ℝ)^(i+2) by rw [pow_succ _ (i+1)]; ring]
    exact mul_le_mul hθ.1 (by exact_mod_cast le_of_not_gt hv) (by positivity) (by linarith [hθ.1])
  linarith [Real.add_one_le_exp (θ * (a:ℝ)/(N:ℝ)^(i+1))]

private theorem sum_decay {U : Type*} (L : Finset U) {N : ℕ} (hN : 8 ≤ N) {i : U → ℕ}
    (hi : Set.InjOn i (↑L : Set U)) (hi' : ∀ l ∈ L, i l ∈ Icc 1 N) (a : ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (1/4:ℝ) 2) :
    ∑ l ∈ L, |shrink N (i l) θ ^ a - low (N^(i l)) a| ≤ 6 := by
  let f (k : ℕ) := |shrink N (k+1) θ ^ a - low (N^(k+1)) a|
  let g (l : U) := i l - 1
  have he (l : U) (hl : l ∈ L) : g l + 1 = i l := Nat.sub_add_cancel (mem_Icc.mp (hi' _ hl)).1
  have hs : L.image g ⊆ range N := by
    intro k hk
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (by have := (mem_Icc.mp (hi' l hl)).2; rw [← he l hl] at this; omega)
  have hf : ∑ l ∈ L, |shrink N (i l) θ ^ a - low (N^(i l)) a| = ∑ k ∈ L.image g, f k := by
    rw [sum_image]
    · exact sum_congr rfl fun l hl => by unfold f; rw [he l hl]
    · intro l hl m hm hlm
      exact hi hl hm (by rw [← he l hl,hlm,he m hm])
  rw [hf]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  apply (sum_le_sum (s := range N) fun k _ => decay_error hN k a hθ).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast
    (show N ≠ 0 by omega))]
  let G (k : ℕ) := cutMultiplier N k a + cutMultiplier N (k+1) a
  have eq (k : ℕ) : cutMultiplier N (k+2) a - cutMultiplier N k a = G (k+1) - G k := by
    unfold G
    ring
  simp_rw [eq]
  rw [sum_range_sub]
  unfold G
  linarith only [(step_unit N N a).2,(step_unit N (N+1) a).2,(step_unit N 0 a).1,(step_unit N 1 a).1]

def scaled (N i j : ℕ) (θ φ : ℝ) (c : ℕ → ℕ → ℂ) (a b : ℕ) :=
  ((shrink N i θ ^ a * shrink N j φ ^ b : ℝ):ℂ) * c a b

def truncated (N i j : ℕ) (c : ℕ → ℕ → ℂ) (a b : ℕ) :=
  ((low (N^i) a * low (N^j) b : ℝ):ℂ) * c a b

theorem poly_decay {U : Type*} (L : Finset U) {N : ℕ} (hN : 8 ≤ N) {i j : U → ℕ}
    (hi : Set.InjOn i (↑L : Set U)) (hi' : ∀ l ∈ L, i l ∈ Icc 1 N)
    (hj : Set.InjOn j (↑L : Set U)) (hj' : ∀ l ∈ L, j l ∈ Icc 1 N)
    {θ φ : ℝ} (hθ : θ ∈ Set.Icc (1/4:ℝ) 2) (hφ : φ ∈ Set.Icc (1/4:ℝ) 2)
    (m : ℕ) (c : ℕ → ℕ → ℂ) :
    (∑ l ∈ L, ‖polynomial m (scaled N (i l) (j l) θ φ c) -
      polynomial m (truncated N (i l) (j l) c)‖^2) ≤ 12 * mass m c := by
  have sub (g k : ℕ → ℕ → ℂ) : ‖polynomial m g - polynomial m k‖^2 =
      mass m (fun a b => g a b - k a b) := by
    rw [show polynomial m g - polynomial m k = polynomial m (fun a b => g a b - k a b) by
      simp only [polynomial_eq,sub_smul,sum_sub_distrib]]
    exact poly_norm _ _ _ actual_axes _ _ _
  simp only [sub,mass]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro a _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro b _
  simp only [scaled,truncated,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hn : 0 < N := by omega
  have hp (k a : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (1/4:ℝ) 2) :
      shrink N k t ^ a ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (shrink_mem hn k ht).1.le _,
      pow_le_one₀ (shrink_mem hn k ht).1.le (shrink_mem hn k ht).2.le⟩
  apply (sum_le_sum (s := L) fun l _ =>
    product_error (hp (i l) a θ hθ) (hp (j l) b φ hφ)
      (low_mem (N^(i l)) a) (low_mem (N^(j l)) b)).trans
  rw [sum_add_distrib]
  linarith only [sum_decay L hN hi hi' a hθ,sum_decay L hN hj hj' b hφ]

end Bidisc.Sampling
end

/-! ## TreeDilation -/

noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

variable {N : ℕ} {θ φ : ℝ} (hN : 0 < N)
    (hθ : θ ∈ Set.Icc (1/4:ℝ) 2) (hφ : φ ∈ Set.Icc (1/4:ℝ) 2)
    (i j : ℕ)

def atShrink (x : Pair) : Bidisk :=
  ⟨((shrink N i θ : ℂ) * rot true x,(shrink N j φ : ℂ) * rot false x),by
    constructor
    · simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (shrink_mem hN i hθ).1.le,
        rot,phase_norm,mul_one] using (shrink_mem hN i hθ).2
    · simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (shrink_mem hN j hφ).1.le,
        rot,phase_norm,mul_one] using (shrink_mem hN j hφ).2⟩

@[fun_prop] theorem continuous_shrink : Continuous (atShrink hN hθ hφ i j) := by
  apply Continuous.subtype_mk
  fun_prop

@[fun_prop] theorem continuous_project (s t m : ℕ) (c : ℕ → ℕ → ℂ) :
    Continuous (project s t m c) := by
  unfold project series
  fun_prop

theorem boundary_scaled (m : ℕ) (c : ℕ → ℕ → ℂ) :
    ∀ᵐ x, onT (polynomial m (scaled N i j θ φ c)) x =
      evalTwo (polynomial m c) (atShrink hN hθ hφ i j x) := by
  filter_upwards [torus_reads.poly m (scaled N i j θ φ c)] with x he
  rw [he,eventually_top.mp (disk_reads.poly m c)]
  unfold series
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [pointCoord,atShrink,scaled,if_true,Bool.false_eq_true,if_false,mul_pow,
    Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem integral_error (m : ℕ) (c : ℕ → ℕ → ℂ) :
    (∫ x, ‖evalTwo (polynomial m c) (atShrink hN hθ hφ i j x) - project (N^i) (N^j) m c x‖^2) =
      ‖polynomial m (scaled N i j θ φ c) - polynomial m (truncated N i j c)‖^2 := by
  rw [norm_sq_T]
  apply integral_congr_ae
  filter_upwards [torus_reads.sub (polynomial m (scaled N i j θ φ c))
    (polynomial m (truncated N i j c)),boundary_scaled hN hθ hφ i j m c,
    torus_reads.poly m (truncated N i j c)] with x he hv hp
  rw [he,hv,hp]
  rfl

private theorem triangle {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (a b : ℂ) :
    r^2 * ‖a‖^2 ≤ 2 * (r^2 * ‖b‖^2) + 2 * ‖a-b‖^2 := by
  have he : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by simpa using norm_add_le (a-b) b
  have h : ‖a‖^2 ≤ 2*‖b‖^2+2*‖a-b‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg (‖a-b‖-‖b‖)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg r),
    mul_le_of_le_one_left (sq_nonneg ‖a-b‖) (pow_le_one₀ hr.1 hr.2 (n := 2))]

theorem single_dilation (m : ℕ) (c : ℕ → ℕ → ℂ) (W : Pair → ℝ)
    (hw : Continuous W) (hb : ∀ x, W x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, W x ^ 2 * ‖evalTwo (polynomial m c) (atShrink hN hθ hφ i j x)‖^2) ≤
      2 * (∫ x, W x ^ 2 * ‖project (N^i) (N^j) m c x‖^2) +
      2 * ‖polynomial m (scaled N i j θ φ c) - polynomial m (truncated N i j c)‖^2 := by
  have hF := (continuous_two (polynomial m c)).comp (continuous_shrink hN hθ hφ i j)
  have hP := continuous_project (N^i) (N^j) m c
  have h₁ := int_cont (μ := volume) ((hw.pow 2).mul (hF.norm.pow 2))
  have h₂ := int_cont (μ := volume) ((hw.pow 2).mul (hP.norm.pow 2))
  have h₃ := int_cont (μ := volume) ((hF.sub hP).norm.pow 2)
  erw [← integral_error hN hθ hφ,← integral_const_mul,← integral_const_mul,
    ← integral_add (h₂.const_mul _) (h₃.const_mul _)]
  exact integral_mono h₁ ((h₂.const_mul _).add (h₃.const_mul _))
    (fun x => triangle (hb x) _ _)

variable {U : Type} (L : Finset U) (w : U → Pair → ℝ) (Z : U → Pair → Bidisk)

def weightedMeasure : Measure Bidisk :=
  ∑ l ∈ L, (volume.withDensity (fun x => ENNReal.ofReal (w l x ^ 2))).map (Z l)

theorem weighted_integral (hw : ∀ l, Continuous (w l)) (hZ : ∀ l, Continuous (Z l))
    (F : H2) :
    eLpNorm (evalTwo F) 2 (weightedMeasure L w Z) ^ 2 =
      ENNReal.ofReal (∑ l ∈ L, ∫ x, w l x ^ 2 * ‖evalTwo F (Z l x)‖^2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp), ENNReal.toReal_ofNat,
    one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0),
    weightedMeasure,lintegral_finset_sum_measure,ENNReal.ofReal_sum_of_nonneg
      (fun l _ => integral_nonneg (fun _ => by positivity))]
  apply sum_congr rfl
  intro l _
  have M := (hZ l).measurable
  have C := (hw l).pow 2
  have I := int_cont (μ := volume) (C.mul (((continuous_two F).comp (hZ l)).norm.pow 2))
  have hf := continuous_two F
  have J : Measurable (fun x => ‖evalTwo F x‖ₑ ^ (2:ℝ)) := by fun_prop
  erw [lintegral_map J M,lintegral_withDensity_eq_lintegral_mul _ C.measurable.ennreal_ofReal (J.comp M)]
  erw [ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ (fun x => by positivity))]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,Function.comp_apply,ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,ENNReal.rpow_two]

theorem weighted_extend (hw : ∀ l, Continuous (w l)) (hZ : ∀ l, Continuous (Z l))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m c, ∑ l ∈ L, (∫ x, w l x ^ 2 * ‖evalTwo (polynomial m c) (Z l x)‖^2) ≤
      C * mass m c) (F : H2) :
    ∑ l ∈ L, (∫ x, w l x ^ 2 * ‖evalTwo F (Z l x)‖^2) ≤ C * ‖F‖^2 := by
  have hp (f : H2) (hf : f ∈ finitePoly) :
      eLpNorm (evalTwo f) 2 (weightedMeasure L w Z) ≤ ENNReal.ofReal (Real.sqrt C * ‖f‖) := by
    change ∀ᶠ m : ℕ in atTop, ∃ c, f = polynomial m c at hf
    obtain ⟨m,c,rfl⟩ := hf.exists
    suffices he : eLpNorm (evalTwo (polynomial m c)) 2 (weightedMeasure L w Z) ^ 2 ≤
        ENNReal.ofReal (Real.sqrt C * ‖polynomial m c‖) ^ 2 from
      le_of_not_gt fun h' => not_lt_of_ge he (ENNReal.pow_lt_pow_left h' (by norm_num))
    rw [weighted_integral L w Z hw hZ,← ENNReal.ofReal_pow (by positivity),mul_pow,
      Real.sq_sqrt hC,show ‖polynomial m c‖^2 = mass m c from poly_norm _ _ _ actual_axes _ _ _]
    exact ENNReal.ofReal_le_ofReal (h m c)
  have he := pow_le_pow_left₀ (bot_le : (0:ℝ≥0∞) ≤ _)
    (extend_square (weightedMeasure L w Z) (Real.sqrt C) hp F) 2
  rw [weighted_integral L w Z hw hZ,← ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt hC] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

end Bidisc.Sampling
end

/-! ## TreeEstimate -/

noncomputable section
namespace Bidisc.Sampling
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one

open Quilt Quilt.Transfer Bidisc.General

theorem general_dilations {n N : ℕ} (hn : 0 < n) (hN : 8 ≤ N) (hs : Quilt.size n ≤ N)
    (P : Weight n) (hl : Large n (Transfer.radius n P.D+P.D) N)
    {θ φ : ℝ} (hθ : θ ∈ Set.Icc (1/4:ℝ) 2) (hφ : φ ∈ Set.Icc (1/4:ℝ) 2)
    (F : H2) :
    ∑ ℓ ∈ paths n, (∫ z, W P N ℓ z ^ 2 *
      ‖evalTwo F (atShrink (show 0 < N by omega) hθ hφ (x n ℓ) (y n ℓ) z)‖^2) ≤
        544 * ‖F‖^2 := by
  have hp : 0 < N := by omega
  have hi (d : Bool) : Set.InjOn (rank d n) (↑(paths n) : Set (List Bool)) := by
    intro a ha b hb
    exact (rank_inj d (mem_paths.mp ha).le (mem_paths.mp hb).le).mp
  have hidx (d : Bool) (a : List Bool) (ha : a ∈ paths n) : rank d n a ∈ Icc 1 N := by
    have e := mem_paths.mp ha
    have hne : a ≠ [] := by intro h; rw [h,List.length_nil] at e; omega
    exact mem_Icc.mpr ⟨rank_pos d e.le hne,(rank_lt d e.le).le.trans hs⟩
  apply weighted_extend (paths n) (W P N)
    (fun ℓ => atShrink hp hθ hφ (x n ℓ) (y n ℓ)) (W_continuous P N)
    (fun _ => continuous_shrink _ _ _ _ _) (by norm_num) _ F
  intro m c
  apply (sum_le_sum (s := paths n) (fun ℓ _ =>
    single_dilation hp hθ hφ (x n ℓ) (y n ℓ) m c (W P N ℓ)
      (W_continuous P N ℓ) (W_bounds P N ℓ))).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hdecay := poly_decay (paths n) hN (hi false) (hidx false)
    (hi true) (hidx true) hθ hφ m c
  change (∑ ℓ ∈ paths n, ‖polynomial m (scaled N (x n ℓ) (y n ℓ) θ φ c) -
    polynomial m (truncated N (x n ℓ) (y n ℓ) c)‖^2) ≤ _ at hdecay
  linarith only [projected P hl m c,hdecay]

/-- The tree estimate, with the threshold independent of the family of
one-variable trigonometric polynomials and of the two radial parameters. -/
theorem tree_estimate (n D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N, ∀ P : General.Family (n+1) D,
      ∀ θ φ : ℝ, ∀ hθ : θ ∈ Set.Icc (1/4:ℝ) 2, ∀ hφ : φ ∈ Set.Icc (1/4:ℝ) 2,
      ∀ F : H2,
        ∑ ℓ ∈ paths (n+1), (∫ z : Angles.Pair,
          (∏ v ∈ Weights.anc (n+1) ℓ, P.p v
            (N^(x (n+1) v.val) • z true - N^(y (n+1) v.val) • z false)) ^ 2 *
          ‖evalTwo F (atShrink hN hθ hφ (x (n+1) ℓ) (y (n+1) ℓ) z)‖^2) ≤
            544 * ‖F‖^2 := by
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop (Quilt.size (n+1)),
    eventually_large (n+1) (Transfer.radius (n+1) D + D)] with N hN hs hl
  intro hp P θ φ hθ hφ F
  refine le_trans (le_of_eq ?_)
    (general_dilations (Nat.succ_pos n) hN hs P.weight hl hθ hφ F)
  apply sum_congr rfl
  intro ℓ hℓ
  apply integral_congr_ae
  filter_upwards with z
  rw [W,P.weight_W _ (mem_paths.mp hℓ)]
  rfl

end Bidisc.Sampling
end

#check V34.main_embedding
#print axioms V34.main_embedding
#check Bidisc.Merged.nehari_projection
#print axioms Bidisc.Merged.nehari_projection
#check Bidisc.Merged.hankel_not_bmo
#print axioms Bidisc.Merged.hankel_not_bmo
#check V34.weak_factorization
#print axioms V34.weak_factorization
#check V34.dyadic_family
#print axioms V34.dyadic_family
#check Bidisc.Merged.strip_limsup
#print axioms Bidisc.Merged.strip_limsup
#check Bidisc.Merged.boundary_square
#print axioms Bidisc.Merged.boundary_square
#check Quilt.selected_pack
#print axioms Quilt.selected_pack
#check Quilt.selected_union
#print axioms Quilt.selected_union
#check Bidisc.Sampling.tree_estimate
#print axioms Bidisc.Sampling.tree_estimate
#check Review.theorem_one
#print axioms Review.theorem_one
#check Bidisc.Merged.nehari_strong
#print axioms Bidisc.Merged.nehari_strong
#check Bidisc.Merged.product_bmo_obstruction
#print axioms Bidisc.Merged.product_bmo_obstruction

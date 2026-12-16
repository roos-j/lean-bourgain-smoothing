import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Conventions and foundational definitions

Formalizations of the labeled definitions and elementary lemmas in the
corresponding section of `blueprint/blueprint.tex`.
-/

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap ENNReal Real FourierTransform

namespace Auto

/--
If `A = [a₋, a₊]` is a compact interval, then its length is
\[
|A| = a₊ - a₋.
\]
-/
def intervalLength (A : Set ℝ) : ℝ :=
  (volume A).toReal

/--
For compact intervals `A, B`,
\[
A+B:=\{a+b:a\in A,\ b\in B\},
\qquad
|A+B|=|A|+|B|.
\]
-/
theorem intervalAdd (aMinus aPlus bMinus bPlus : ℝ) (ha : aMinus ≤ aPlus)
    (hb : bMinus ≤ bPlus) :
    intervalLength (Set.image2 (fun a b : ℝ ↦ a + b)
      (Set.Icc aMinus aPlus) (Set.Icc bMinus bPlus)) =
      intervalLength (Set.Icc aMinus aPlus) + intervalLength (Set.Icc bMinus bPlus) := by
  have himage : Set.image2 (fun a b : ℝ ↦ a + b)
      (Set.Icc aMinus aPlus) (Set.Icc bMinus bPlus) =
      Set.Icc (aMinus + bMinus) (aPlus + bPlus) := by
    ext x
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨add_le_add hy.1 hz.1, add_le_add hy.2 hz.2⟩
    · intro hx
      rcases le_total x (aMinus + bPlus) with h | h
      · refine ⟨aMinus, ⟨le_rfl, ha⟩, x - aMinus, ?_, by ring⟩
        constructor <;> linarith [hx.1]
      · refine ⟨x - bPlus, ?_, bPlus, ⟨hb, le_rfl⟩, by ring⟩
        constructor <;> linarith [hx.2]
  rw [himage]
  simp only [intervalLength, Real.volume_Icc, ENNReal.toReal_ofReal,
    sub_nonneg.mpr ha, sub_nonneg.mpr hb,
    sub_nonneg.mpr (add_le_add ha hb)]
  ring

/--
For compact intervals `A, B`,
\[
A-B:=\{a-b:a\in A,\ b\in B\},
\qquad
|A-B|=|A|+|B|.
\]
-/
theorem intervalSub (aMinus aPlus bMinus bPlus : ℝ) (ha : aMinus ≤ aPlus)
    (hb : bMinus ≤ bPlus) :
    intervalLength (Set.image2 (fun a b : ℝ ↦ a - b)
      (Set.Icc aMinus aPlus) (Set.Icc bMinus bPlus)) =
      intervalLength (Set.Icc aMinus aPlus) + intervalLength (Set.Icc bMinus bPlus) := by
  have himage : Set.image2 (fun a b : ℝ ↦ a - b)
      (Set.Icc aMinus aPlus) (Set.Icc bMinus bPlus) =
      Set.Icc (aMinus - bPlus) (aPlus - bMinus) := by
    ext x
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨sub_le_sub hy.1 hz.2, sub_le_sub hy.2 hz.1⟩
    · intro hx
      rcases le_total x (aMinus - bMinus) with h | h
      · refine ⟨aMinus, ⟨le_rfl, ha⟩, aMinus - x, ?_, by ring⟩
        constructor <;> linarith [hx.1]
      · refine ⟨x + bMinus, ?_, bMinus, ⟨le_rfl, hb⟩, by ring⟩
        constructor <;> linarith [hx.2]
  rw [himage]
  simp only [intervalLength, Real.volume_Icc, ENNReal.toReal_ofReal,
    sub_nonneg.mpr ha, sub_nonneg.mpr hb,
    sub_nonneg.mpr (sub_le_sub ha hb)]
  ring

/--
For `x ∈ ℝ`,
\[
e(x):=e^{2\pi i x}.
\]
-/
def exponential (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/--
For `x, ξ ∈ ℝ`,
\[
e_ξ(x):=e(ξx).
\]
-/
def frequencyCharacter (ξ : ℝ) : ℝ → ℂ :=
  fun x ↦ exponential (ξ * x)

/--
For `ξ ∈ ℝ`,
\[
\langle ξ\rangle:=(1+|ξ|^2)^{1/2}.
\]
-/
def japaneseBracket (ξ : ℝ) : ℝ :=
  Real.sqrt (1 + |ξ| ^ 2)

/--
For `g ∈ L¹(ℝ)`, define the inverse Fourier transform and check notation by
\[
\mathcal F^{-1}g(x):=\int_\mathbb R g(ξ)e(xξ)\,dξ,
\qquad
\check g:=\mathcal F^{-1}g.
\]
-/
def inverseFourierTransform (g : ℝ → ℂ) : ℝ → ℂ :=
  fun x ↦ 𝓕⁻ g x

/--
An `L²` Plancherel representative of the Fourier transform.

This auxiliary definition is used by the raw dyadic maps `P` and `Q` that
formalize `\label{def:dyadic-cutoffs}`.  It is deliberately not used to
define `sobolevNorm`; the latter takes an `Lp` input directly.  The zero
branch is outside `L²` and is excluded by the hypotheses of source-facing
results that use this representative.
-/
def aux_l2Fourier (f : ℝ → ℂ) : ℝ → ℂ := by
  classical
  exact if hf : MemLp f 2 volume then
    fun ξ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ (hf.toLp f)) ξ
  else 0

/--
For `σ ≥ 0`,
\[
\|f\|_{H^{-σ}}^2
:=\int_\mathbb R |\widehat f(ξ)|^2\langle ξ\rangle^{-2σ}\,dξ.
\]
The Fourier transform on `L²` is its Plancherel extension.
-/
def sobolevNorm (σ : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) : ℝ≥0∞ :=
  eLpNorm
    (fun ξ ↦ (japaneseBracket ξ ^ (-σ)) • (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ) 2 volume

/--
For measurable `f : ℝ → ℂ` and `h ∈ ℝ`,
\[
\Delta_hf(x):=f(x)\overline{f(x+h)}.
\]
-/
def multiplicativeDifference (h : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x ↦ f x * starRingEnd ℂ (f (x + h))

/--
For `\mathbf h=(h₁,\ldots,h_s)∈\mathbb R^s`,
\[
\Delta_{\mathbf h}f:=\Delta_{h₁}\cdots\Delta_{h_s}f.
\]
-/
def iteratedMultiplicativeDifference :
    (s : ℕ) → (Fin s → ℝ) → (ℝ → ℂ) → ℝ → ℂ
  | 0, _, f => f
  | s + 1, h, f =>
      multiplicativeDifference (h 0)
        (iteratedMultiplicativeDifference s (fun i ↦ h i.succ) f)

/-- The Fourier supremum in `uNorm` uses the integral transform on `L¹` and
the Plancherel transform on its additional `L²` domain. Outside both domains
the extended value is infinite. -/
def aux_uniformityFourierSup (f : ℝ → ℂ) : ℝ≥0∞ := by
  classical
  exact if Integrable f then eLpNorm (𝓕 f) ∞ volume
    else if MemLp f 2 volume then eLpNorm (aux_l2Fourier f) ∞ volume
    else ∞

/-- On integrable inputs the Fourier supremum in `uNorm` is computed by the Fourier integral. -/
lemma aux_uniformityFourierSup_of_integrable {f : ℝ → ℂ} (hf : Integrable f) :
    aux_uniformityFourierSup f = eLpNorm (𝓕 f) ∞ volume := by
  simp [aux_uniformityFourierSup, hf]

/-- The raw Fourier integral gives a lower bound for the supremum used by `uNorm`. -/
lemma aux_rawFourierSup_le_uniformityFourierSup (f : ℝ → ℂ) :
    eLpNorm (𝓕 f) ∞ volume ≤ aux_uniformityFourierSup f := by
  by_cases hf : Integrable f
  · rw [aux_uniformityFourierSup_of_integrable hf]
  · have hz : 𝓕 f = 0 := by
      funext ξ
      rw [Real.fourier_eq]
      exact integral_undef ((Real.fourierIntegral_convergent_iff ξ).not.mpr hf)
    simp [hz]

/-- The Fourier supremum in `uNorm` depends only on the almost-everywhere class. -/
lemma aux_uniformityFourierSup_congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    aux_uniformityFourierSup f = aux_uniformityFourierSup g := by
  by_cases hf : Integrable f
  · rw [aux_uniformityFourierSup_of_integrable hf,
      aux_uniformityFourierSup_of_integrable (hf.congr h)]
    congr 1
    funext ξ
    rw [Real.fourier_eq, Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]
  · have hg : ¬ Integrable g := fun h' ↦ hf (h'.congr h.symm)
    by_cases hf₂ : MemLp f 2 volume
    · have hg₂ := hf₂.ae_eq h
      have heq : hf₂.toLp f = hg₂.toLp g := (MemLp.toLp_eq_toLp_iff _ _).mpr h
      simp [aux_uniformityFourierSup, hf, hg, hf₂, hg₂, aux_l2Fourier, heq]
    · have hg₂ : ¬ MemLp g 2 volume := fun h' ↦ hf₂ (h'.ae_eq h.symm)
      simp [aux_uniformityFourierSup, hf, hg, hf₂, hg₂]

/--
Whenever the right-hand side is finite, define
\[
\|f\|_{u^{s+2}}^{2^s}
:=\int_{\mathbb R^s}\|\widehat{\Delta_{\mathbf h}f}\|_\infty\,d\mathbf h.
\]
In particular,
\[
\|f\|_{u^2}=\|\widehat f\|_\infty,
\qquad
\|f\|_{u^3}^2=\int_\mathbb R
\|\widehat{\Delta_hf}\|_\infty\,dh.
\]
-/
def uNorm (r : ℕ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  if r = 2 then
    aux_uniformityFourierSup f
  else if 2 < r then
    (∫⁻ h : Fin (r - 2) → ℝ,
        aux_uniformityFourierSup (iteratedMultiplicativeDifference (r - 2) h f)) ^
      (1 / ((2 : ℝ) ^ (r - 2)))
  else 0

/--
Whenever the integral is absolutely convergent, define
\[
\Lambda_χ(f₀,f₁,f₂):=
\iint_{\mathbb R^2}f₀(x)f₁(x+t)f₂(x+t^2)χ(t)\,dt\,dx.
\]
-/
def trilinearForm (χ : ℝ → ℝ) (f₀ f₁ f₂ : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, ∫ t : ℝ,
    f₀ x * f₁ (x + t) * f₂ (x + t ^ 2) * (χ t : ℂ)

/--
\[
\mathcal I_χ(f₀,f₁,f₂):=|\Lambda_χ(f₀,f₁,f₂)|.
\]
-/
def trilinearFormAbs (χ : ℝ → ℝ) (f₀ f₁ f₂ : ℝ → ℂ) : ℝ :=
  ‖trilinearForm χ f₀ f₁ f₂‖

/--
Let `A₁,\ldots,A_r` be compact intervals and let `ψ∈C_c^1(\mathbb R)`. Define
\[
R_ψ:=1+\sup\{|t|:t\in\operatorname{supp}ψ\},
\]
with supremum `0` when `ψ=0`.
-/
def supportRadius (ψ : ℝ → ℝ) : ℝ := by
  classical
  exact if hψ : ψ = 0 then 1
    else 1 + sSup (Set.image (fun t : ℝ ↦ |t|) (tsupport ψ))

/--
\[
\mathcal S(A₁,\ldots,A_r;ψ):=
2+\max\left\{
|A₁|,\ldots,|A_r|,R_ψ^2,
\|ψ\|_1,\|ψ\|_2,\|ψ'\|_1,\|ψ'\|_2
\right\}.
\]
This is a size parameter, not an inequality constant.
-/
def sizeParameter {r : ℕ} (A : Fin r → Set ℝ) (ψ : ℝ → ℝ) : ℝ :=
  2 + max (sSup (Set.range fun i ↦ intervalLength (A i)))
    (max (supportRadius ψ ^ 2)
      (max (eLpNorm ψ 1 volume).toReal
        (max (eLpNorm ψ 2 volume).toReal
          (max (eLpNorm (deriv ψ) 1 volume).toReal
            (eLpNorm (deriv ψ) 2 volume).toReal))))

/--
Auxiliary raw-Fourier homogeneity used to prove
`\label{lem:u-invariances}`.  It is stated for arbitrary functions because
the Bochner integral is homogeneous without an integrability hypothesis.
-/
lemma aux_fourier_smul (a : ℂ) (f : ℝ → ℂ) :
    𝓕 (a • f) = a • 𝓕 f := by
  exact VectorFourier.fourierIntegral_const_smul 𝐞 volume (innerₗ ℝ) f a

/--
Auxiliary raw-Fourier translation identity used to prove
`\label{lem:u-invariances}`.
-/
lemma aux_fourier_translate (y : ℝ) (f : ℝ → ℂ) :
    𝓕 (fun x ↦ f (x + y)) = fun ξ ↦ 𝐞 (y * ξ) • 𝓕 f ξ := by
  change VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) (fun x ↦ f (x + y)) =
    fun ξ ↦ 𝐞 (y * ξ) • VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) f ξ
  simpa [Function.comp_def, mul_comm] using
    (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ ℝ) f y)

/--
Auxiliary raw-Fourier conjugation identity used to prove
`\label{lem:u-invariances}`.
-/
lemma aux_fourier_conj (g : ℝ → ℂ) :
    𝓕 (fun x ↦ starRingEnd ℂ (g x)) =
      fun ξ ↦ starRingEnd ℂ ((𝓕 g) (-ξ)) := by
  funext ξ
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  change (𝐞 (-inner ℝ x ξ) : ℂ) • star (g x) =
    star ((𝐞 (-inner ℝ x (-ξ)) : ℂ) • g x)
  rw [star_smul]
  congr 1
  have hphase : (𝐞 (-inner ℝ x ξ) : ℂ) =
      star (𝐞 (-inner ℝ x (-ξ)) : ℂ) := by
    change (𝐞 (-inner ℝ x ξ) : ℂ) =
      starRingEnd ℂ (𝐞 (-inner ℝ x (-ξ)) : ℂ)
    rw [← Circle.coe_inv_eq_conj (𝐞 (-inner ℝ x (-ξ)) : Circle)]
    rw [← AddChar.map_neg_eq_inv]
    congr 1
    simp
    rfl
  exact hphase

/--
Every raw Fourier integral is almost-everywhere strongly measurable: it is
continuous for integrable input and identically zero otherwise.  This permits
the reflection change of variables in `aux_fourier_linf_conj`.
-/
lemma aux_fourier_aestronglyMeasurable (g : ℝ → ℂ) :
    AEStronglyMeasurable (𝓕 g) volume := by
  by_cases hg : Integrable g volume
  · exact
      (VectorFourier.fourierIntegral_continuous (e := 𝐞) (μ := volume)
        (L := innerₗ ℝ) Real.continuous_fourierChar (by fun_prop) hg).aestronglyMeasurable
  · have hz : 𝓕 g = 0 := by
      funext ξ
      rw [Real.fourier_eq]
      exact integral_undef ((Real.fourierIntegral_convergent_iff ξ).not.mpr hg)
    rw [hz]
    exact aestronglyMeasurable_zero

/--
Translation does not change the `L^\infty` size of a raw Fourier transform.
This is an auxiliary step for `\label{lem:u-invariances}`.
-/
lemma aux_fourier_linf_translate (y : ℝ) (f : ℝ → ℂ) :
    eLpNorm (𝓕 (fun x ↦ f (x + y))) ∞ volume = eLpNorm (𝓕 f) ∞ volume := by
  rw [aux_fourier_translate]
  apply eLpNorm_congr_norm_ae
  filter_upwards with ξ
  simp

/--
Complex conjugation does not change the `L^\infty` size of a raw Fourier
transform.  This is an auxiliary step for `\label{lem:u-invariances}`.
-/
lemma aux_fourier_linf_conj (f : ℝ → ℂ) :
    eLpNorm (𝓕 (fun x ↦ starRingEnd ℂ (f x))) ∞ volume = eLpNorm (𝓕 f) ∞ volume := by
  rw [aux_fourier_conj]
  have hstar :
      eLpNorm (fun ξ ↦ starRingEnd ℂ ((𝓕 f) (-ξ))) ∞ volume =
        eLpNorm (fun ξ ↦ (𝓕 f) (-ξ)) ∞ volume := by
    apply eLpNorm_congr_norm_ae
    filter_upwards with ξ
    simp
  exact hstar.trans <| by
    simpa only [Function.comp_def] using
      (eLpNorm_comp_measurePreserving (p := ∞) (μ := volume) (ν := volume)
        (f := fun ξ : ℝ ↦ -ξ) (g := 𝓕 f) (aux_fourier_aestronglyMeasurable f)
        (Measure.measurePreserving_neg volume))

/-- Equality of pointwise moduli of continuous L² operators extends
from Schwartz inputs by density. -/
private lemma aux_l2_modulus_eq_of_schwartz
    (A B : Lp (α := ℝ) ℂ 2 volume → Lp (α := ℝ) ℂ 2 volume)
    (hA : Continuous A) (hB : Continuous B)
    (hd : ∀ φ : 𝓢(ℝ, ℂ), ∀ᵐ x ∂volume, ‖A (φ.toLp 2 volume) x‖ = ‖B (φ.toLp 2 volume) x‖)
    (u : Lp (α := ℝ) ℂ 2 volume) : ∀ᵐ x ∂volume, ‖A u x‖ = ‖B u x‖ := by
  let N : Lp (α := ℝ) ℂ 2 volume → Lp (α := ℝ) ℝ 2 volume :=
    lipschitzWith_one_norm.compLp (norm_zero : ‖(0 : ℂ)‖ = 0)
  have hN : Continuous N := lipschitzWith_one_norm.continuous_compLp _
  have hcoe (w : Lp (α := ℝ) ℂ 2 volume) : ∀ᵐ x ∂volume, N w x = ‖w x‖ :=
    lipschitzWith_one_norm.coeFn_compLp _ w
  have h : N (A u) = N (B u) := by
    refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top).induction_on (p := fun w ↦ N (A w) = N (B w)) u
        (isClosed_eq (hN.comp hA) (hN.comp hB)) ?_
    intro φ
    apply Lp.ext
    filter_upwards [hcoe (A (φ.toLp 2 volume)), hcoe (B (φ.toLp 2 volume)), hd φ]
      with x h₁ h₂ h₃ using h₁.trans (h₃.trans h₂.symm)
  filter_upwards [hcoe (A u), hcoe (B u)] with x h₁ h₂
  rw [← h₁, ← h₂, h]

/-- Translating an L² input preserves the essential supremum of its Plancherel transform. -/
lemma aux_l2Fourier_linf_translate (y : ℝ) (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    eLpNorm (aux_l2Fourier (fun x ↦ f (x + y))) ∞ volume = eLpNorm (aux_l2Fourier f) ∞ volume := by
  let T := Lp.compMeasurePreserving (E := ℂ) (p := 2) (· + y) (measurePreserving_add_right volume y)
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  have hT : Continuous T := (Lp.isometry_compMeasurePreserving _).continuous
  have hd (φ : 𝓢(ℝ, ℂ)) : ∀ᵐ x ∂volume, ‖F (T (φ.toLp 2 volume)) x‖ = ‖F (φ.toLp 2 volume) x‖ := by
    let ψ : 𝓢(ℝ, ℂ) := φ.compSubConstCLM ℂ (-y)
    have hψ (x : ℝ) : ψ x = φ (x + y) := by simp [ψ]
    have htranslate : T (φ.toLp 2 volume) = ψ.toLp 2 volume := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (φ.toLp 2 volume)
          (measurePreserving_add_right volume y),
        (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp 2 volume),
        ψ.coeFn_toLp 2 volume] with x h₁ h₂ h₃
      exact h₁.trans (h₂.trans ((hψ x).symm.trans h₃.symm))
    rw [htranslate]
    change ∀ᵐ x ∂volume, ‖(𝓕 (ψ.toLp 2 volume)) x‖ = ‖(𝓕 (φ.toLp 2 volume)) x‖
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume, (𝓕 φ).coeFn_toLp 2 volume] with x h₁ h₂
    rw [h₁, h₂]
    change ‖𝓕 (ψ : ℝ → ℂ) x‖ = ‖𝓕 (φ : ℝ → ℂ) x‖
    rw [funext hψ, aux_fourier_translate]
    simp
  have hm := aux_l2_modulus_eq_of_schwartz (fun u ↦ F (T u)) F
    (F.continuous.comp hT) F.continuous hd (hf.toLp f)
  have ht : MemLp (fun x ↦ f (x + y)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume y)
  have heq : T (hf.toLp f) = ht.toLp _ :=
    Lp.toLp_compMeasurePreserving hf (measurePreserving_add_right volume y)
  change ∀ᵐ x ∂volume, ‖F (T (hf.toLp f)) x‖ = ‖F (hf.toLp f) x‖ at hm
  rw [heq] at hm
  simpa only [aux_l2Fourier, dite_eq_left ht, dite_eq_left hf] using
    (eLpNorm_congr_norm_ae (p := ∞) hm)

/-- Conjugating an L² input preserves the essential supremum of its Plancherel transform. -/
lemma aux_l2Fourier_linf_conj (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    eLpNorm (aux_l2Fourier (fun x ↦ starRingEnd ℂ (f x))) ∞ volume =
      eLpNorm (aux_l2Fourier f) ∞ volume := by
  let C := Complex.conjCLE.toContinuousLinearMap
  let T := C.compLpL 2 (volume : Measure ℝ)
  let R := Lp.compMeasurePreserving (E := ℂ) (p := 2) Neg.neg
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  have hR : Continuous R := (Lp.isometry_compMeasurePreserving _).continuous
  have hd (φ : 𝓢(ℝ, ℂ)) :
      ∀ᵐ x ∂volume, ‖F (T (φ.toLp 2 volume)) x‖ = ‖R (F (φ.toLp 2 volume)) x‖ := by
    let ψ : 𝓢(ℝ, ℂ) := φ.postcompCLM C
    have htranslate : T (φ.toLp 2 volume) = ψ.toLp 2 volume := by
      apply Lp.ext
      filter_upwards [C.coeFn_compLp (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
        ψ.coeFn_toLp 2 volume]
        with x h₁ h₂ h₃
      exact h₁.trans ((congrArg C h₂).trans h₃.symm)
    rw [htranslate]
    change ∀ᵐ x ∂volume, ‖(𝓕 (ψ.toLp 2 volume)) x‖ = ‖R (𝓕 (φ.toLp 2 volume)) x‖
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume,
      Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2 volume) (Measure.measurePreserving_neg volume),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
        ((𝓕 φ).coeFn_toLp 2 volume)]
        with x h₁ h₂ h₃
    rw [h₁, h₂.trans h₃]
    change ‖𝓕 (fun x ↦ starRingEnd ℂ (φ x)) x‖ = ‖𝓕 (φ : ℝ → ℂ) (-x)‖
    rw [aux_fourier_conj]
    simp
  have hm := aux_l2_modulus_eq_of_schwartz (fun u ↦ F (T u)) (fun u ↦ R (F u))
    (F.continuous.comp T.continuous) (hR.comp F.continuous) hd (hf.toLp f)
  have ht : MemLp (fun x ↦ starRingEnd ℂ (f x)) 2 volume := hf.star
  have heq : T (hf.toLp f) = ht.toLp _ := by
    apply Lp.ext
    filter_upwards [C.coeFn_compLp (hf.toLp f), hf.coeFn_toLp, ht.coeFn_toLp] with x h₁ h₂ h₃
    exact h₁.trans ((congrArg C h₂).trans h₃.symm)
  change ∀ᵐ x ∂volume, ‖F (T (hf.toLp f)) x‖ = ‖R (F (hf.toLp f)) x‖ at hm
  rw [heq] at hm
  simp only [aux_l2Fourier, dite_eq_left ht, dite_eq_left hf]
  refine (eLpNorm_congr_norm_ae (p := ∞) hm).trans ?_
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  exact (eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving _ hneg)).trans
    (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hneg)

/-- Homogeneity of the Fourier supremum on the integral and Plancherel domains. -/
lemma aux_uniformityFourierSup_smul (a : ℂ) (f : ℝ → ℂ) :
    aux_uniformityFourierSup (a • f) = ENNReal.ofReal ‖a‖ * aux_uniformityFourierSup f := by
  by_cases ha : a = 0
  · subst a
    have hz : 𝓕 (0 : ℝ → ℂ) = 0 := by simpa only [zero_smul] using aux_fourier_smul 0 f
    simp [aux_uniformityFourierSup, integrable_zero, hz]
  by_cases hf : Integrable f
  · rw [aux_uniformityFourierSup_of_integrable hf,
      aux_uniformityFourierSup_of_integrable ((integrable_smul_iff ha f).mpr hf),
      aux_fourier_smul, eLpNorm_const_smul, ofReal_norm]
  have hna : ¬ Integrable (a • f) := fun h ↦ hf ((integrable_smul_iff ha f).mp h)
  by_cases hf₂ : MemLp f 2 volume
  · have ha₂ := hf₂.const_smul a
    simp only [aux_uniformityFourierSup, hf, hna, hf₂, ha₂, ite_true, ite_false,
      aux_l2Fourier, dite_true, MemLp.toLp_const_smul, map_smul]
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, ofReal_norm]
  · have hna₂ : ¬ MemLp (a • f) 2 volume := fun h ↦ hf₂ (by
      simpa [smul_smul, ha] using h.const_smul a⁻¹)
    simp [aux_uniformityFourierSup, hf, hf₂, hna, hna₂, ofReal_norm, ha]

/-- Translation preserves the Fourier supremum on both Fourier domains. -/
lemma aux_uniformityFourierSup_translate (y : ℝ) (f : ℝ → ℂ) :
    aux_uniformityFourierSup (fun x ↦ f (x + y)) = aux_uniformityFourierSup f := by
  have hmem (p : ℝ≥0∞) :
      MemLp (fun x ↦ f (x + y)) p volume ↔ MemLp f p volume := by
    constructor
    · intro h
      simpa [Function.comp_def] using
        h.comp_measurePreserving (measurePreserving_add_right volume (-y))
    · intro h
      exact h.comp_measurePreserving (measurePreserving_add_right volume y)
  have hint : Integrable (fun x ↦ f (x + y)) ↔ Integrable f := by
    simpa only [memLp_one_iff_integrable] using hmem 1
  by_cases hf : Integrable f
  · rw [aux_uniformityFourierSup_of_integrable hf,
      aux_uniformityFourierSup_of_integrable (hint.mpr hf)]
    exact aux_fourier_linf_translate y f
  by_cases hf₂ : MemLp f 2 volume
  · simpa only [aux_uniformityFourierSup, hint, hmem, hf, hf₂, ite_false, ite_true] using
      aux_l2Fourier_linf_translate y f hf₂
  · simp only [aux_uniformityFourierSup, hint, hmem, hf, hf₂, ite_false]

/-- Conjugation preserves the Fourier supremum on both Fourier domains. -/
lemma aux_uniformityFourierSup_conj (f : ℝ → ℂ) :
    aux_uniformityFourierSup (fun x ↦ starRingEnd ℂ (f x)) = aux_uniformityFourierSup f := by
  have hmem (p : ℝ≥0∞) :
      MemLp (fun x ↦ starRingEnd ℂ (f x)) p volume ↔ MemLp f p volume := by
    change MemLp (star f) p volume ↔ MemLp f p volume
    exact ⟨fun h ↦ by simpa using h.star, fun h ↦ h.star⟩
  have hint : Integrable (fun x ↦ starRingEnd ℂ (f x)) ↔ Integrable f := by
    simpa only [memLp_one_iff_integrable] using hmem 1
  by_cases hf : Integrable f
  · rw [aux_uniformityFourierSup_of_integrable hf,
      aux_uniformityFourierSup_of_integrable (hint.mpr hf)]
    exact aux_fourier_linf_conj f
  by_cases hf₂ : MemLp f 2 volume
  · simpa only [aux_uniformityFourierSup, hint, hmem, hf, hf₂, ite_false, ite_true] using
      aux_l2Fourier_linf_conj f hf₂
  · simp only [aux_uniformityFourierSup, hint, hmem, hf, hf₂, ite_false]

/--
The first multiplicative difference removes the phase of a complex scalar.
This is an auxiliary algebraic step for `\label{lem:u-invariances}`.
-/
lemma aux_multiplicativeDifference_smul (a : ℂ) (h : ℝ) (f : ℝ → ℂ) :
    multiplicativeDifference h (a • f) =
      (Complex.normSq a : ℂ) • multiplicativeDifference h f := by
  funext x
  simp only [multiplicativeDifference, Pi.smul_apply, smul_eq_mul, map_mul]
  calc
    a * f x * ((starRingEnd ℂ) a * (starRingEnd ℂ) (f (x + h))) =
        (a * (starRingEnd ℂ) a) * (f x * (starRingEnd ℂ) (f (x + h))) := by ring
    _ = _ := by rw [Complex.mul_conj]

/--
Multiplicative differences square a real scalar.  This supplies the induction
step for the scalar homogeneity of iterated differences.
-/
lemma aux_multiplicativeDifference_real_smul (c h : ℝ) (f : ℝ → ℂ) :
    multiplicativeDifference h ((c : ℂ) • f) =
      ((c ^ 2 : ℝ) : ℂ) • multiplicativeDifference h f := by
  funext x
  simp [multiplicativeDifference, mul_assoc]
  ring

/--
For a positive number of differences, scalar multiplication produces the
expected power of `Complex.normSq`.  This is an auxiliary lemma for
`\label{lem:u-invariances}`.
-/
lemma aux_iteratedMultiplicativeDifference_smul_succ :
    ∀ (s : ℕ) (h : Fin (s + 1) → ℝ) (a : ℂ) (f : ℝ → ℂ),
      iteratedMultiplicativeDifference (s + 1) h (a • f) =
        ((Complex.normSq a ^ (2 ^ s) : ℝ) : ℂ) •
          iteratedMultiplicativeDifference (s + 1) h f := by
  intro s
  induction s with
  | zero =>
      intro h a f
      simpa [iteratedMultiplicativeDifference] using
        aux_multiplicativeDifference_smul a (h 0) f
  | succ s ih =>
      intro h a f
      change multiplicativeDifference (h 0)
        (iteratedMultiplicativeDifference (s + 1) (fun i ↦ h i.succ) (a • f)) =
          ((Complex.normSq a ^ (2 ^ (s + 1)) : ℝ) : ℂ) •
            multiplicativeDifference (h 0)
              (iteratedMultiplicativeDifference (s + 1) (fun i ↦ h i.succ) f)
      rw [ih (fun i ↦ h i.succ) a f]
      rw [aux_multiplicativeDifference_real_smul]
      congr 1
      push_cast
      rw [← pow_mul]
      congr 1

/--
Iterated multiplicative differences commute with translation.  This is an
auxiliary algebraic step for `\label{lem:u-invariances}`.
-/
lemma aux_iteratedMultiplicativeDifference_translate :
    ∀ (s : ℕ) (h : Fin s → ℝ) (y : ℝ) (f : ℝ → ℂ),
      iteratedMultiplicativeDifference s h (fun x ↦ f (x + y)) =
        fun x ↦ iteratedMultiplicativeDifference s h f (x + y) := by
  intro s
  induction s with
  | zero =>
      intro h y f
      rfl
  | succ s ih =>
      intro h y f
      rw [iteratedMultiplicativeDifference, iteratedMultiplicativeDifference]
      rw [ih (fun i ↦ h i.succ) y f]
      funext x
      simp only [multiplicativeDifference]
      ring_nf

/--
Iterated multiplicative differences commute with complex conjugation.  This
is an auxiliary algebraic step for `\label{lem:u-invariances}`.
-/
lemma aux_iteratedMultiplicativeDifference_conj :
    ∀ (s : ℕ) (h : Fin s → ℝ) (f : ℝ → ℂ),
      iteratedMultiplicativeDifference s h (fun x ↦ starRingEnd ℂ (f x)) =
        fun x ↦ starRingEnd ℂ (iteratedMultiplicativeDifference s h f x) := by
  intro s
  induction s with
  | zero =>
      intro h f
      rfl
  | succ s ih =>
      intro h f
      rw [iteratedMultiplicativeDifference, iteratedMultiplicativeDifference]
      rw [ih (fun i ↦ h i.succ) f]
      funext x
      simp [multiplicativeDifference]

/--
The extended nonnegative norm of the scalar arising after `s + 1`
multiplicative differences.  This is the numerical normalization used by the
scalar part of `\label{lem:u-invariances}`.
-/
lemma aux_normSq_pow_enorm (a : ℂ) (s : ℕ) :
    (↑‖((Complex.normSq a ^ (2 ^ s) : ℝ) : ℂ)‖₊ : ℝ≥0∞) =
      (ENNReal.ofReal ‖a‖) ^ (2 ^ (s + 1)) := by
  rw [← enorm_eq_nnnorm, ← ofReal_norm]
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hnonneg : 0 ≤ Complex.normSq a ^ (2 ^ s) :=
    pow_nonneg (Complex.normSq_nonneg a) _
  rw [abs_of_nonneg hnonneg, ENNReal.ofReal_pow (Complex.normSq_nonneg a)]
  rw [Complex.normSq_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg a), ← pow_mul]
  congr 1
  ring

/-- The Fourier supremum of a positive-order difference scales by the norm of the
scalar to the power given by the number of vertices in the difference. -/
lemma aux_uniformityFourierSup_iterated_smul_succ (s : ℕ) (h : Fin (s + 1) → ℝ)
    (a : ℂ) (f : ℝ → ℂ) :
    aux_uniformityFourierSup (iteratedMultiplicativeDifference (s + 1) h (a • f)) =
      (ENNReal.ofReal ‖a‖) ^ (2 ^ (s + 1)) *
        aux_uniformityFourierSup (iteratedMultiplicativeDifference (s + 1) h f) := by
  rw [aux_iteratedMultiplicativeDifference_smul_succ, aux_uniformityFourierSup_smul,
    ofReal_norm, enorm_eq_nnnorm, aux_normSq_pow_enorm]

/-- Homogeneity of the extended uniformity quantity, including functions of infinite size. -/
lemma aux_uNorm_smul (r : ℕ) (hr : 2 ≤ r) (a : ℂ) (f : ℝ → ℂ) :
    uNorm r (a • f) = ENNReal.ofReal ‖a‖ * uNorm r f := by
  rcases Nat.eq_or_lt_of_le hr with hr | hr
  · subst r
    exact aux_uniformityFourierSup_smul a f
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ r by omega)
  have hs : s + 3 - 2 = s + 1 := by omega
  have hne : s + 3 ≠ 2 := by omega
  have hgt : 2 < s + 3 := by omega
  simp only [uNorm, ite_eq_right hne, ite_eq_left hgt]
  rw [hs]
  simp_rw [aux_uniformityFourierSup_iterated_smul_succ]
  rw [lintegral_const_mul' _ _ (by simp), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have hpow : ((2 ^ (s + 1) : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ (s + 1))) = 1 := by
    norm_num [Nat.cast_pow]
  rw [hpow, ENNReal.rpow_one]

/--
Let `r≥2`, `a∈\mathbb C`, `y∈\mathbb R`, and let `f` have finite `u^r`
quantity. Then
\[
\|af\|_{u^r}=|a|\|f\|_{u^r},
\qquad
\|x\mapsto f(x+y)\|_{u^r}=\|f\|_{u^r},
\qquad
\|\overline f\|_{u^r}=\|f\|_{u^r}.
\]
-/
theorem uNormInvariances (r : ℕ) (hr : 2 ≤ r) (a : ℂ) (y : ℝ) (f : ℝ → ℂ)
    (_hf : uNorm r f ≠ ∞) :
    uNorm r (a • f) = ENNReal.ofReal ‖a‖ * uNorm r f ∧
      uNorm r (fun x ↦ f (x + y)) = uNorm r f ∧
        uNorm r (fun x ↦ starRingEnd ℂ (f x)) = uNorm r f := by
  refine ⟨aux_uNorm_smul r hr a f, ?_⟩
  rcases Nat.eq_or_lt_of_le hr with hr | hr
  · subst r
    exact ⟨aux_uniformityFourierSup_translate y f, aux_uniformityFourierSup_conj f⟩
  have hne : r ≠ 2 := ne_of_gt hr
  simp only [uNorm, ite_eq_right hne, ite_eq_left hr]
  constructor
  · simp_rw [aux_iteratedMultiplicativeDifference_translate, aux_uniformityFourierSup_translate]
  · simp_rw [aux_iteratedMultiplicativeDifference_conj, aux_uniformityFourierSup_conj]

/--
For every `f∈L^2(\mathbb R)`,
\[
\int_\mathbb R\|\Delta_hf\|_2^2\,dh=\|f\|_2^4.
\]
If `f` is `1`-bounded and supported in a compact interval `A`, then
\[
\left(\int_\mathbb R\|\Delta_hf\|_2^2\,dh\right)^{1/2}\leq|A|.
\]
-/
theorem differenceL2Identity (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    (∫⁻ h : ℝ, (eLpNorm (multiplicativeDifference h f) 2 volume) ^ (2 : ℝ)) =
        (eLpNorm f 2 volume) ^ (4 : ℝ) ∧
      ∀ A : Set ℝ, (∃ a b : ℝ, a ≤ b ∧ A = Set.Icc a b) →
        (∀ᵐ x ∂volume, x ∉ A → f x = 0) →
          (∀ᵐ x ∂volume, ‖f x‖ ≤ 1) →
            (∫⁻ h : ℝ, (eLpNorm (multiplicativeDifference h f) 2 volume) ^ (2 : ℝ)) ^
                (1 / (2 : ℝ)) ≤ ENNReal.ofReal (intervalLength A) := by
  let F : ℝ → ℝ≥0∞ := fun x ↦ ‖f x‖ₑ ^ (2 : ℝ)
  have hF : AEMeasurable F volume := by
    exact ENNReal.continuous_rpow_const.aemeasurable.comp_aemeasurable
      hf.aestronglyMeasurable.enorm
  have hnormSq : eLpNorm f 2 volume ^ (2 : ℝ) = ∫⁻ x, F x := by
    simpa [F] using
      (eLpNorm_nnreal_pow_eq_lintegral (f := f) (p := (2 : NNReal)) (by norm_num))
  have hinner (h : ℝ) :
      (eLpNorm (multiplicativeDifference h f) 2 volume) ^ (2 : ℝ) =
        ∫⁻ x, F x * F (x + h) := by
    simpa [F, multiplicativeDifference, enorm_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] using
      (eLpNorm_nnreal_pow_eq_lintegral (f := multiplicativeDifference h f)
        (p := (2 : NNReal)) (by norm_num))
  have hprod : AEMeasurable (Function.uncurry fun h x : ℝ ↦ F x * F (x + h))
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ F p.2) (volume.prod volume) := hF.comp_snd
    have h2 : AEMeasurable (fun p : ℝ × ℝ ↦ F (p.1 + p.2)) (volume.prod volume) := by
      simpa [Function.comp_def] using
        hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_add volume volume)
    change AEMeasurable (fun p : ℝ × ℝ ↦ F p.2 * F (p.2 + p.1)) (volume.prod volume)
    convert h1.mul h2 using 1
    ext p
    simp [add_comm]
  have hidentity :
      (∫⁻ h : ℝ, (eLpNorm (multiplicativeDifference h f) 2 volume) ^ (2 : ℝ)) =
        (eLpNorm f 2 volume) ^ (4 : ℝ) := by
    calc
      ∫⁻ h : ℝ, (eLpNorm (multiplicativeDifference h f) 2 volume) ^ (2 : ℝ) =
          ∫⁻ h : ℝ, ∫⁻ x : ℝ, F x * F (x + h) := by simp_rw [hinner]
      _ = ∫⁻ x : ℝ, ∫⁻ h : ℝ, F x * F (x + h) := lintegral_lintegral_swap hprod
      _ = ∫⁻ x : ℝ, F x * ∫⁻ h : ℝ, F h := by
        apply lintegral_congr
        intro x
        have hshift : AEMeasurable (fun h : ℝ ↦ F (x + h)) volume := by
          simpa [Function.comp_def] using hF.comp_quasiMeasurePreserving
            (measurePreserving_add_left volume x).quasiMeasurePreserving
        have htranslate : (∫⁻ h : ℝ, F (x + h)) = ∫⁻ h : ℝ, F h :=
          lintegral_add_left_eq_self F x
        rw [lintegral_const_mul'' _ hshift, htranslate]
      _ = (∫⁻ x : ℝ, F x) * ∫⁻ h : ℝ, F h := lintegral_mul_const'' _ hF
      _ = (eLpNorm f 2 volume) ^ (4 : ℝ) := by
        rw [← hnormSq]
        norm_num [ENNReal.rpow_natCast, ← pow_add]
  refine ⟨hidentity, ?_⟩
  intro A hA hzero hbound
  rcases hA with ⟨a, b, hab, rfl⟩
  have hFle : F ≤ᵐ[volume] (Set.Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) := by
    filter_upwards [hzero, hbound] with x hxzero hxbound
    by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx]
      have henorm : ‖f x‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hxbound
      exact ENNReal.rpow_le_one henorm (by norm_num)
    · rw [Set.indicator_of_notMem hx]
      simp [F, hxzero hx]
  have hroot :
      (∫⁻ h : ℝ, (eLpNorm (multiplicativeDifference h f) 2 volume) ^ (2 : ℝ)) ^
          (1 / (2 : ℝ)) = (eLpNorm f 2 volume) ^ (2 : ℝ) := by
    rw [hidentity, ← ENNReal.rpow_mul]
    norm_num
  calc
    (∫⁻ h : ℝ, (eLpNorm (multiplicativeDifference h f) 2 volume) ^ (2 : ℝ)) ^
          (1 / (2 : ℝ)) = (eLpNorm f 2 volume) ^ (2 : ℝ) := hroot
    _ = ∫⁻ x, F x := hnormSq
    _ ≤ ∫⁻ x, (Set.Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) x :=
      lintegral_mono_ae hFle
    _ = ∫⁻ x in Set.Icc a b, (1 : ℝ≥0∞) := lintegral_indicator measurableSet_Icc _
    _ = volume (Set.Icc a b) := setLIntegral_one _
    _ = ENNReal.ofReal (intervalLength (Set.Icc a b)) := by
      simp only [intervalLength]
      rw [ENNReal.ofReal_toReal measure_Icc_lt_top.ne]

end Auto

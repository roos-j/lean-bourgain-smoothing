# Formalization status

## Introduction

Lean file: BourgainSmoothing/Auto/Introduction.lean

### Definitions

None.

### Theorems

\label{thm:main}: [Proof completed] (Lean: bourgainTrilinearSmoothing) (2026-12-15 18:47 PST)

## Conventions and foundational definitions

Lean file: BourgainSmoothing/Auto/ConventionsAndFoundationalDefinitions.lean

### Definitions

\label{def:intervals}: [Completed] (Lean: intervalLength, intervalAdd, intervalSub) (2026-08-27 22:47 PDT)
\label{def:fourier-sobolev}: [Completed] (Lean: exponential, frequencyCharacter, japaneseBracket, inverseFourierTransform, sobolevNorm) (2026-08-27 20:45 PDT)
\label{def:uniformity}: [Completed] (Lean: multiplicativeDifference, iteratedMultiplicativeDifference, uNorm) (2026-12-15 18:54 PST)
\label{def:trilinear-form}: [Completed] (Lean: trilinearForm, trilinearFormAbs) (2026-08-27 20:45 PDT)
\label{def:size-parameter}: [Completed] (Lean: supportRadius, sizeParameter) (2026-08-27 20:45 PDT)

### Theorems

\label{lem:u-invariances}: [Proof completed] (Lean: uNormInvariances) (2026-12-15 18:54 PST)
\label{lem:difference-l2}: [Proof completed] (Lean: differenceL2Identity) (2026-08-27 22:45 PDT)

## Explicit auxiliary cutoffs

Lean file: BourgainSmoothing/Auto/ExplicitAuxiliaryCutoffs.lean

### Definitions

\label{def:smooth-step}: [Completed] (Lean: smoothStep, smoothStepRegularity) (2026-12-15 18:47 PST)
\label{def:spatial-cutoff}: [Completed] (Lean: spatialCutoff) (2026-08-27 20:45 PDT)
\label{def:dyadic-cutoffs}: [Completed] (Lean: lowFrequencyCutoff, dyadicCutoff, annularCutoff, P, Q) (2026-08-27 20:45 PDT)

### Theorems

\label{lem:smooth-step-bounds}: [Proof completed] (Lean: smoothStepBounds) (2026-08-27 23:03 PDT)
\label{lem:spatial-cutoff-bounds}: [Proof completed] (Lean: spatialCutoffBounds) (2026-08-27 23:19 PDT)
\label{lem:dyadic-kernel-bounds}: [Proof completed] (Lean: dyadicKernelBounds) (2026-08-28 00:43 PDT)
\label{lem:dyadic-reconstruction}: [Proof completed] (Lean: dyadicReconstructionAndMultiplierBounds, dyadicMultiplierBound) (2026-12-15 18:47 PST)

## Fourier estimates for products of cutoffs

Lean file: BourgainSmoothing/Auto/FourierEstimatesForProductsOfCutoffs.lean

### Definitions

None.

### Theorems

\label{lem:fourier-l1-h1}: [Proof completed] (Lean: fourierL1LeFromH1) (2026-12-15 18:47 PST)
\label{lem:product-cutoff-fourier}: [Proof completed] (Lean: productCutoffFourierBounds, productCutoffFourierBoundsChi) (2026-12-15 18:47 PST)

## Gowers differencing and u3 control

Lean file: BourgainSmoothing/Auto/GowersDifferencingAndU3Control.lean

### Definitions

None.

### Theorems

\label{prop:gowers-differencing}: [Proof completed] (Lean: gowersDifferencing) (2026-12-15 18:47 PST)
\label{lem:separation-selection}: [Proof completed] (Lean: separationSelection) (2026-12-15 18:47 PST)
\label{prop:u3-control}: [Proof completed] (Lean: u3Control) (2026-12-15 18:47 PST)

## Dual difference interchange

Lean file: BourgainSmoothing/Auto/DualDifferenceInterchange.lean

### Definitions

None.

### Theorems

\label{lem:measurable-linearization}: [Proof completed] (Lean: measurableFourierSupremumLinearization) (2026-08-28 06:37 PDT)
\label{thm:dual-difference-interchange}: [Proof completed] (Lean: dualDifferenceInterchange) (2026-12-15 18:54 PST)

## Quadratic oscillation and bilinear smoothing

Lean file: BourgainSmoothing/Auto/QuadraticOscillationAndBilinearSmoothing.lean

### Definitions

None.

### Theorems

\label{lem:quadratic-oscillatory}: [Proof completed] (Lean: quadraticOscillatoryIntegralEstimate) (2026-12-15 18:47 PST)
\label{prop:bilinear-sobolev}: [Proof completed] (Lean: bilinearSobolevEstimates) (2026-12-15 18:47 PST)

## Sobolev norms of multiplicative differences

Lean file: BourgainSmoothing/Auto/SobolevNormsOfMultiplicativeDifferences.lean

### Definitions

None.

### Theorems

\label{thm:sobolev-difference}: [Proof completed] (Lean: sobolevDifferenceEstimate) (2026-12-15 18:54 PST)
\label{cor:sobolev-difference-s1}: [Proof completed] (Lean: sobolevDifferenceEstimateS1) (2026-08-28 10:25 PDT)

## Degree lowering and normalized smoothing

Lean file: BourgainSmoothing/Auto/DegreeLoweringAndNormalizedSmoothing.lean

### Definitions

\label{def:admissible-data}: [Completed] (Lean: AdmissibleSupportData) (2026-12-15 18:47 PST)

### Theorems

\label{lem:first-dualization}: [Proof completed] (Lean: firstDualization) (2026-08-28 10:40 PDT)
\label{thm:u2-control}: [Proof completed] (Lean: u2Control) (2026-12-15 18:54 PST)
\label{lem:second-dualization}: [Proof completed] (Lean: secondDualization) (2026-08-28 11:41 PDT)
\label{thm:normalized-smoothing}: [Proof completed] (Lean: normalizedNonlinearSmoothing) (2026-12-15 18:54 PST)
\label{cor:homogeneous-normalized}: [Proof completed] (Lean: homogeneousNormalizedSmoothing) (2026-08-28 12:27 PDT)

## Localization and dyadic L-infinity decay

Lean file: BourgainSmoothing/Auto/LocalizationAndDyadicLInfinityDecay.lean

### Definitions

\label{def:main-interaction-data}: [Completed] (Lean: mainInteractionData) (2026-08-27 22:09 PDT)

### Theorems

\label{lem:main-interaction-admissible}: [Proof completed] (Lean: mainInteractionDataAdmissible) (2026-12-15 18:47 PST)
\label{lem:trilinear-localization}: [Proof completed] (Lean: trilinearFormSpatialLocalization) (2026-12-15 18:47 PST)
\label{lem:localized-sobolev-decay}: [Proof completed] (Lean: localizedNegativeSobolevDecay) (2026-08-28 14:13 PDT)
\label{prop:dyadic-linfty-decay}: [Proof completed] (Lean: dyadicLInfinityDecay) (2026-12-15 18:47 PST)

## The nondecaying endpoint and interpolation

Lean file: BourgainSmoothing/Auto/NondecayingEndpointAndInterpolation.lean

### Definitions

None.

### Theorems

\label{lem:quadratic-average}: [Proof completed] (Lean: quadraticAveragingOperator) (2026-12-15 18:47 PST)
\label{cor:l32-endpoint}: [Proof completed] (Lean: nondecayingLThreeHalvesEndpoint) (2026-12-15 18:47 PST)
\label{prop:special-interpolation}: [Proof completed] (Lean: specialBilinearInterpolation) (2026-08-28 16:36 PDT)
\label{prop:dyadic-l2-decay}: [Proof completed] (Lean: dyadicL2Smoothing) (2026-12-15 18:47 PST)

## Dyadic summation and proof of the main theorem

Lean file: BourgainSmoothing/Auto/DyadicSummationAndProofOfMainTheorem.lean

### Definitions

None.

### Theorems

\label{lem:l2-endpoint}: [Proof completed] (Lean: elementaryL2Endpoint) (2026-08-28 17:26 PDT)
\label{lem:weighted-dyadic-square}: [Proof completed] (Lean: weightedDyadicSquareEstimate) (2026-12-15 18:47 PST)
\label{lem:geometric-summation}: [Proof completed] (Lean: geometricSummationConstant) (2026-12-15 18:47 PST)
\label{lem:interaction-size-comparison}: [Proof completed] (Lean: interactionSizeComparison) (2026-12-15 18:47 PST)

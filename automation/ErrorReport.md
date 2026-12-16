# Error report

## 2026-08-27 20:11 PDT — `blueprint/blueprint.tex`, lines 1261–1271

In the proof of \(\texttt{lem:localized-sobolev-decay}\), the auxiliary function is
defined as \(u := \kappa_k * g\) on line 1261, but the subsequent claims use the
undefined symbol \(\nu\). The three occurrences have been corrected to \(u\).

## 2026-08-27 20:13 PDT — `blueprint/blueprint.tex`, line 423

The estimate on line 412 is \(2\lVert w\rVert_1 + \lVert w''\rVert_1\).
Applying it to the preceding bounds for \(m\) therefore gives
\(2\cdot2^4 + 2^9\), rather than \(2^4 + 2^9\). The corrected bound remains
strictly smaller than \(2^{10}\), so the displayed statement and its constant
are unchanged.

## 2026-12-15 18:44 PST — `blueprint/blueprint.tex`, lines 254–257

The proof of `lem:u-invariances` gave the factor \(|a|^{2^s}\) for
\(\Delta_{\mathbf h}(af)\) at every order. At \(s=0\) the empty difference
is the identity, so the factor is \(a\). The blueprint now treats \(r=2\)
separately by Fourier linearity and takes the absolute value in the norm.
For \(s\geq1\), the first difference pairs \(a\) with its conjugate and
the displayed formula applies. `uNormInvariances` proves both cases.

## 2026-12-15 18:44 PST — proof details differing from the blueprint

- **Domain of the uniformity quantities (`def:uniformity`, lines 188–208).**
  The blueprint defines these quantities when the right-hand side is finite.
  Lean uses an extended nonnegative real value. It takes the Fourier integral
  on \(L^1\), the Plancherel transform on \(L^2\setminus L^1\), and gives
  the Fourier supremum the value \(+\infty\) outside both domains. At
  higher orders this convention applies to each iterated difference.
- **Dyadic kernels (`lem:dyadic-kernel-bounds`, lines 400–423).**
  The blueprint applies the general inequality
  \(\|\check w\|_1\leq 2\|w\|_1+\|w''\|_1\) to \(q\) and \(m\).
  `dyadicKernelBounds` integrates the polynomial pieces by parts, cancels
  their boundary terms, and integrates the pointwise majorants
  \(16/(1+x^2)\) for \(\check q\) and \(1024/(64+x^2)\) for \(\check m\).
  These give the stated bounds \(2^6\) and \(2^{10}\).
- **Gowers differencing (`prop:gowers-differencing`, lines 565–593).**
  `gowersDifferencing` combines the Jacobian and the two Fourier rescalings
  into \(\lvert(c_2-c_1)(c_3-c_1)\rvert^{-1/2}\). Together with
  \(\lvert c_1\rvert^{-1}\) from the outer substitution, this is at most
  \(\delta^{-2}\). Using \(\delta\leq1\) recovers the blueprint's
  \(\delta^{-3}\) before taking a square root, and hence its displayed
  \(4S^2 M\delta^{-3/2}\) bound.
- **Parameter selection for \(u^3\) control (`prop:u3-control`, lines 646–693).**
  The blueprint keeps the individual interval lengths in \(\alpha,\beta\)
  through the selection step. `u3Control` uses the threshold
  \(I^2/(4S^2)\), separation \(I^2/(16S^4)\), upper separation bound
  \(4S\), and product-cutoff Gowers constant at most \(64S^2\). Its
  intermediate fifth-power coefficient is \(2^{16}S^{11}\), compared with
  the blueprint's \(2^{13}S^{11}\). Taking fifth roots gives the stated
  \(2^4 S^3\|f_0\|_{u^3}^{1/5}\) in both proofs.
- **Measurable families (`lem:measurable-linearization` and
  `thm:dual-difference-interchange`, lines 699 and 729).** Lean assumes
  joint Borel measurability of the chosen representatives. The blueprint
  says “jointly measurable.” Applications to Lebesgue-space functions
  use measurable representatives in the formal proof.
- **Dual difference interchange (`thm:dual-difference-interchange`, lines 757–813).**
  The blueprint bounds \(S_0\) using \(|A|\) and \(\|\chi\|_1\).
  `dualDifferenceInterchange` first proves finiteness for its averaged
  function in \(L^1\cap L^2\). In the subsequent Cauchy–Schwarz estimate
  it uses \(\|\chi\|_1\leq |J|\). The intermediate coefficient is
  \(2^{3/4}|A|^{1/2}|J|^{3/4}\). The same size parameter absorbs this
  coefficient into \(2S^2\).
- **Quadratic oscillation (`lem:quadratic-oscillatory`, lines 838–864).**
  The blueprint splits the integral at a distance \(|b|^{-1/2}\) from its
  stationary point in the quadratic regime, and integrates by parts in the
  linear regime. `quadraticOscillatoryIntegralEstimate` uses the same
  coefficient regimes and invokes the repository's second- and first-derivative
  van der Corput lemmas on the support interval. Their intermediate bounds
  give the stated \(2^5\mathcal S^2(1+\max(|a|,|b|))^{-1/2}\).
- **Bilinear Sobolev estimates (`prop:bilinear-sobolev`, lines 891–904).**
  The blueprint obtains the multiplier formula on Schwartz functions and
  extends it by density. `bilinearSobolevEstimates` writes the form as an
  \(L^2\) pairing, Fourier transforms the integral of translated \(L^2\)
  functions, and obtains the multiplier identity almost everywhere directly
  in \(L^2\). Both arguments then apply the quadratic estimate, Plancherel
  and Cauchy–Schwarz with the displayed constant.
- **Sobolev estimates for differences (`thm:sobolev-difference`, lines 935–954).**
  The blueprint integrates the Fourier correlation over a diagonal strip of
  width \(2R\). `sobolevDifferenceEstimate` first computes the correlation
  at a fixed frequency by the convolution formula and Plancherel, applies
  Cauchy–Schwarz to the translated factors, and then integrates over
  \([-R,R]\). This gives the same low-frequency term
  \(2|A|^2 R U^{2^{s-1}}\) and the same optimizing radius.
- **Degree lowering and normalized smoothing (`thm:u2-control` and
  `thm:normalized-smoothing`, lines 1040–1048 and 1130–1154).**
  In both dualizations, Lean divides the dual function by the full size
  parameter \(S\). The blueprint divides by
  \(A_\chi=\max(1,\|\chi\|_1)\). Since \(A_\chi\leq S\), the normalized
  functions are still one-bounded. Scaling back gives \(S^{2/5}\) in the
  first step and \(S^{159/320}\) in the second.
  After applying the bilinear estimate, Lean uses \(|A_0|^{1/2}\leq S\)
  in the last coefficient comparison. The resulting power is
  \(S^{802/320}\), with numerical factor at most \(16\).
  Since \(S\geq2\), this gives the stated \(2^6S^3\) and Sobolev
  exponent \(1/320\).
- **Localized Sobolev decay (`lem:localized-sobolev-decay`, lines 1246–1284).**
  The blueprint forms the second primitive \(u=\kappa_k*g\) and integrates
  by parts twice against the spatial cutoff and Fourier phase.
  `localizedNegativeSobolevDecay` performs these integrations on the
  translated kernel against the same test function, split into the cutoff's
  three polynomial pieces. The boundary terms cancel. Lean combines the low-
  and high-frequency squared energies before taking a square root, obtaining
  \(2^{19}(2+|I|)2^{-k/4}\).
- **Quadratic averaging (`lem:quadratic-average`, lines 1352–1365).**
  The blueprint bounds the support length of the pushforward density by
  \((R_\chi+1/2)^2\). `quadraticAveragingOperator` uses the coordinate
  \(u=(t-1/2)^2\), bounds the density by \(u^{-1/2}\) on
  \((0,(R_\chi+1)^2]\), and proves the required case of Young's inequality
  by Cauchy–Schwarz and Hölder. This gives the stated norm bound
  \(4(1+R_\chi)^{1/3}\).
- **Interpolation (`prop:special-interpolation`, lines 1407–1425).**
  The blueprint divides the analytic family by the two endpoint constants
  after treating zero constants separately. `specialBilinearInterpolation`
  applies the two-boundary-constant form of the three-lines theorem directly
  to \(T(f_z,g_z)\). It yields the same coefficient
  \(A_0^{1/4}A_1^{3/4}\), including when an endpoint constant vanishes.
- **Final summation (`thm:main`, lines 1578–1624).** The blueprint writes
  the high-frequency bound as an infinite sum. Lean applies the weighted
  dyadic square estimate and Cauchy–Schwarz to each finite partial sum, then
  uses \(L^2\) reconstruction and continuity of the trilinear form to pass to
  the limit. The low-frequency coefficient is \(2\Sigma\), the high-frequency
  coefficient is \(2^{22}\Sigma^2\), and their sum is at most
  \((2^{22}+1)\Sigma^2\leq2^{23}\Sigma^2\).

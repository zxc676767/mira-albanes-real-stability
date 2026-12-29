# Hermitian-Gauge Realizability, Exact Obstructions, and Real Stability for Mira-Albanés's Cycle-Matching Polynomial

This repository contains the manuscript (`paper.tex`, `paper.pdf`) and a standalone, zero-dependency **Lean 4.16.0** formalization (`lean/`) studying Jhon Jader Mira-Albanés's averaged skew-symmetric characteristic polynomial (`arXiv:2612.29742`, December 2026)
$$\overline{P}_G(x) := \frac{1}{n!}\sum_{\lambda \in S_n} \det(xI_n + iB_\lambda)$$
and its multivariate weighted generalization $\overline{P}_{G,\mathbf{w}}(\mathbf{x})$.

## Relation to Independent Work

Two independent GitHub works address Mira-Albanés's Conjecture 6.6 and Remark 6.7:
- **`Caleshu/math-conjectures`** (`ResearchNotes/AverageMatchingRealRooted.md`, Dec 2026) proves Mira-Albanés's Conjecture 6.6—real-rootedness and multivariate real stability of $\overline{P}_{G,\mathbf{w}}(\mathbf{x})$ for **all** finite simple graphs—via a block-selection transversal-averaging lemma.
- **`mihai14feb/mira-albanes-remark-6-7`** (2026) disproves Mira-Albanés's Remark 6.7 (existence of a real skew-symmetric matrix with exact edge support) via a 96-vertex unicyclic graph verified in Lean 4, and states a characterization for multivariate diagonal realization.

Our distinct, non-overlapping contributions in this paper are:
1. the explicit **single-Hermitian gauge construction** with concrete phase angles $\theta_{2k} = \arccos(c_{2k})$ and the **sharp algebraic coboundary obstruction** $(z-xy)^2 \le \frac{1}{9} < \frac{64}{81} \le (1-x^2)(1-y^2)$ characterizing single-Hermitian diagonal realizability across all weighted bipartite graphs;
2. the elementary **Rolle convex-interpolation proof** for all generalized theta graphs $\Theta_{s,p}$ and intersecting equi-length even-cycle graphs;
3. the explicit closed-form **$C_4$-book cubic** $H_m(v) = 15v^3 - 30mv^2 + (15m^2 - 40m)v + 13m(m-1)$ with universal three-point sign-alternation proof for all $m \ge 1$;
4. **sharp cycle-weight real-rootedness intervals** $[-2,2]$ on $C_{2k}$ and $[-1,2]$ on $K_4$; and
5. a **standalone zero-dependency Lean 4.16.0 formalization** (9 audited theorems).

## Main Mathematical Results

1. **Theorem 1 (Universal Hermitian-Gauge Realization & Multivariate Real Stability for Weighted Cactus Graphs):**
   Proves that $c_{2k} = |[x^{2k-1}]\tanh(x)| = \frac{2(2^{2k}-1)\zeta(2k)}{\pi^{2k}}$ satisfies $0 < c_{2k+2} \le \frac{4}{\pi^2} c_{2k} < c_{2k} \le c_4 = \frac{1}{3} < 1$ for all $k \ge 2$, and constructs an explicit single $n\times n$ Hermitian matrix $H_{G,\mathbf{w}}$ with gauge angles $\theta_{2k} = \arccos(c_{2k}) \in (0,\pi/2)$ such that $\overline{P}_{G,\mathbf{w}}(\mathbf{x}) = \det(\operatorname{diag}(\mathbf{x}) + H_{G,\mathbf{w}})$ for every weighted cactus graph $(G,\mathbf{w})$. This establishes multivariate real stability and univariate real-rootedness for all weighted cactus graphs.

2. **Theorem 2 (Exact Characterization of Hermitian-Gauge Realizability for Bipartite Graphs):**
   Proves that a weighted bipartite graph $(G,\mathbf{w})$ admits a single-matrix Hermitian determinantal realization $\det(\operatorname{diag}(\mathbf{x}) + H) = \overline{P}_{G,\mathbf{w}}(\mathbf{x})$ **if and only if** $G$ is a cactus graph. Every bipartite non-cactus contains an induced even-cycle theta subgraph $\Theta(a,b,c)$ ($a \equiv b \equiv c \pmod 2$) whose cycle holonomies violate the algebraic bound $(z - xy)^2 \le \frac{1}{9} < \frac{64}{81} \le (1-x^2)(1-y^2)$.

3. **Theorem 3 (Real-Rootedness Beyond Hermitian Realizability):**
   Proves real-rootedness of $\overline{P}_G(x)$ for four infinite non-cactus families:
   - **Complete graphs $K_n$ ($n \ge 1$):** $\overline{P}_{K_n}(x) = \frac{1}{2}((x+i)^n + (x-i)^n)$ with simple real roots $\cot(\frac{(2j-1)\pi}{2n})$.
   - **All generalized theta graphs $\Theta_{s,p}$ ($s \ge 2, p \ge 2$)** (including $K_{2,p}$) and **intersecting equi-length even-cycle graphs** via a Rolle Convex-Interpolation Lemma handling arbitrary root multiplicities.
   - **All $C_4$-books $B_m$ ($m \ge 1$)** (containing both $C_4$ and $C_6$ cycles), via the exact factorization $\overline{P}_{B_m}(x) = \frac{1}{15}(x^2-1)^{m-2} H_m(x^2-1)$ and strict sign alternations at $v = -1, 0, m, +\infty$.

4. **Theorem 4 (Sharp Cycle-Weight Thresholds & Independent Multivariate Stability Verification):**
   Establishes exact real-rootedness intervals $w \in [-2,2]$ on $C_{2k}$ ($k \ge 2$) and $w \in [-1,2]$ on $K_4$ (with $w_4 = -2/3$ strictly interior), discusses the full resolution of multivariate real stability via block-selection transversal averaging in `Caleshu/math-conjectures`, and provides independent verification across $15{,}000/15{,}000$ passing directional-slice tests on $C_4, K_4, K_{2,3}, K_{3,3}, K_5, K_6, B_2, Q_3$.

## Lean 4.16.0 Formalization (`lean/`)

Zero external dependencies, zero `sorry`, zero `Classical.choice`, zero custom axioms.

| Theorem (`MiraAlbanes`) | Verified Statement | Axioms |
| :--- | :--- | :--- |
| `tanh_c4_c6_c8_bounds` | $\tan x \cos x = \sin x$ identities and $0 < c_{10} < c_8 < c_6 < c_4 = 1/3 < 1$ | `propext, Quot.sound` |
| `gaugeW_norm_sq` | $\|3e^{i\theta_4}\|^2 = 9$ in the concrete ring $\mathbb{Z}[\sqrt{8},i]$ | none |
| `hermitian_C4_det_identity` | Exact $4\times 4$ determinant $\det(3(\operatorname{diag}(\mathbf{x}) + H_{C_4})) = 81\overline{P}_{C_4}(\mathbf{x})$ | `propext, Quot.sound` |
| `hermitian_gauge_obstruction_K23` | $(cD - ab)^2 \neq (D^2 - a^2)(D^2 - b^2)$ for all $a,b,c \in (0, D/3]$ | `propext, Quot.sound` |
| `complete_graph_recurrence` | $D_{n+2}(x) = 2x D_{n+1}(x) - (x^2+1)D_n(x)$ for all $n \in \mathbb{N}, x \in \mathbb{Z}$ | `propext, Quot.sound` |
| `c4_book_sign_changes` | $H_m(-1) < 0$, $H_m(0) > 0$, $H_m(m) < 0$ for all $m \ge 2$ | `propext, Quot.sound` |
| `c4_book_factorization_m2` | $15\overline{P}_{B_2}(x) = H_2(x^2-1)$ for all $x \in \mathbb{Z}$ | `propext, Quot.sound` |
| `c4_weight_range_K4` | $K_4$ real-rooted iff $-1 \le w \le 2$; strict interior for $w_4 = -2/3$ | `propext, Quot.sound` |
| `exact_real_rooted_certificates` | Integer $u = x^2$ sign-alternation brackets for $C_4, K_4, K_{2,3}, K_{3,3}, B_2, B_3, Q_3$ | `propext` |

## Build Instructions

### LaTeX Manuscript
```bash
pdflatex paper.tex
pdflatex paper.tex
```

### Lean 4.16.0 Verification & Axiom Audit
```bash
cd lean
lake build
```
To re-print the axiom audit for every theorem:
```bash
cd lean
lake env lean MiraAlbanes/Audit.lean
```

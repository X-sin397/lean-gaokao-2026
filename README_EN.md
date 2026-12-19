# 2026 Gaokao Mathematics (Five Papers) — Formalized in Lean

Kernel-verified formal proofs of **all 100 problems** from five 2026 Chinese gaokao mathematics papers,
with **zero `sorry`**, **zero `axiom`**, and **zero `admit`**.

| Paper         | Problems | Directory                                                   |
| ------------- | -------- | ----------------------------------------------------------- |
| Beijing       | 21       | `FullProofs/` (23 files, incl. 2 supplementary proof files) |
| New Gaokao I  | 19       | `FullProofsI/`                                              |
| New Gaokao II | 19       | `FullProofsII/`                                             |
| Shanghai      | 21       | `FullProofsSH/`                                             |
| Tianjin       | 20       | `FullProofsTJ/`                                             |

In total **102 Lean files, 9,311 lines**. Every problem is proved end-to-end and checked
against the original exam images.

This project was made by a **junior high school student** **with AI assistance**, as a way to learn  
formal mathematics and the Lean proof assistant.

**An honest note on AI assistance**: the author was responsible for analyzing the problems, devising  
the mathematical approach, and checking the results; the LLM helped with writing Lean  
code, constructing proof chains, and debugging. This is **not** a "fully independent" work. However,  
every conclusion is checked line-by-line by the Lean kernel — whether a proof is valid depends not  
on the credibility of the AI or the author, but only on the kernel.

Geometry problems use coordinates plus vectors / inner products: the given conditions are taken as  
hypotheses, while intermediate quantities are all derived through kernel-checked proof chains —  
conclusions are never smuggled in as hypotheses.

[中文版 / Chinese version](README.md)

## Source verification and anti-misstatement

Every formalized statement was checked **directly against images of the original exam papers**,  
not against circulated online "recall" text. For each paper's source, the list of recall-version  
errors, and the weakened claims found and corrected, see [`SOURCES.md`](SOURCES.md).

Serious issues found and corrected during verification:

- **Tianjin 20(3)**: an online recall version gave the answer `a=0`. The original asks for the  
  largest `a` with `(n+1)^a ≤ ∏f(1/k)`; the correct answer is `a=1/3`. This project proves both  
  that `a=1/3` works and that any `a>1/3` fails.
- **New Gaokao II 15**: a recall version had the histogram bar heights swapped; the correct  
  readings give Q1=370, median=381, p̂=0.15.
- **New Gaokao I 6**: a recall version read `x+2eˣ+a`; the original is `f(x)=(x+2)/(eˣ+a)`.
- **Shanghai 17**: the second SO₂ datum is `51.84` (not 81.94).

The per-problem end-to-end coverage record is in [`COVERAGE.md`](COVERAGE.md).  
Original exam PDFs are not distributed in this repository.

## Directory

```
gaokao2026/
├── FullProofs/          # Beijing, 23 files
├── FullProofsI/         # New Gaokao I, 19 files
├── FullProofsII/        # New Gaokao II, 19 files
├── FullProofsSH/        # Shanghai, 21 files
├── FullProofsTJ/        # Tianjin, 20 files
├── SOURCES.md           # source images and verification record
├── COVERAGE.md          # per-problem end-to-end coverage checklist
├── verify_all.sh        # full kernel-verification script
├── Statements.lean      # Lean statements of the 21 Beijing problems
├── lakefile.toml        # Mathlib dependency lock
└── lean-toolchain       # Lean version lock
```

## Reproduction

Requires Lean 4.37.0-rc1 and Mathlib (locked at commit `1ebec2bd369461e7029b8b89e71f1a38fdf48e92`).

```bash
cd gaokao2026
lake update
lake exe cache get     # optional: download precompiled Mathlib
for f in FullProofs*/*.lean; do lake env lean "$f" || exit 1; done
```

If `lake update` cannot reach GitHub, use a mirror:

```bash
git config --global url."https://mirror.sjtu.edu.cn/git/lean4-packages/".insteadOf https://github.com/leanprover-community/
```

## Highlights by paper

### Beijing (21)

- Sets, complex modulus, hyperbola, binomial, monotonicity of an odd function, vector extremum
- Q10 inner-product identity gives cos∠ABC ∈ [5/16, 73/80]; Q13 formalizes lg with `logb 10`
- Q14 coordinates give area √3 and volume 2√3/3; Q15 all four claims about `|x²−cos x−c²|`
- Q18 dihedral cosine 2/3; Q19 ellipse + Vieta gives k=±√2/4; Q20 tangent gives m=2, n=1
- Q21 property P gives at most 12 ones in a 5×4 grid, with a construction reaching 12

### New Gaokao I (19)

- 8 single-choice + 3 multiple-choice + 3 fill-in + 5 proof problems
- Q14 block sums give q³≤3/2 with an explicit attaining construction; Q17 full product probability space and memorylessness
- Q18 ellipse + Vieta + area chain; Q19 new definition D(x₀), f(0)≥1 and monotonicity

### New Gaokao II (19)

- 8 single-choice + 3 multiple-choice + 3 fill-in + 5 proof problems
- Q11 equilateral triangle / parabola minimum area √3/15 with equality construction; Q15 histogram per original bars
- Q16 solid geometry via inner products
- Q17 trigonometric identities prove an obtuse triangle; perimeter 3+√2 when the area is √7/4
- Q18 ellipse latus rectum, two-way locus equation, center classification, and translated conic classification
- Q19 tangent parameters a=-3,b=1; m≥ln4 (both directions); minimum k=-2 (sufficiency and necessity)

### Shanghai (21)

- 12 fill-in + 4 multiple-choice + 5 proof problems
- Q17 exact proof that the correlation coefficient r∈(0,1) and regression comparison; Q20 focal chord formula and λ≥9/7 (both directions)
- Q21 permutation-based new definition: both strictly increasing and strictly decreasing cases proved end-to-end (the official answer omitted the latter)

### Tianjin (20)

- 9 single-choice + 6 fill-in + 5 proof problems
- Q14 range of λ+μ; Q15 parabola multiple-choice; Q19 general-n summation identity
- Q20 convexity over the full interval and the two-sided proof that the maximum is a=1/3

## Formalization conventions

- Multiple-choice: prove the mathematical statement for the correct option; reject wrong options by counterexample or the correct statement.
- Fill-in: prove the exact value or the complete range.
- "Find the maximum/range" problems: prove the bound **and** attainability, or both directions of an iff — never a weakened claim.
- New definitions such as D(x₀), property P, and "accompanying" complex numbers are formalized literally as in the original.

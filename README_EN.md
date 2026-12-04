# 2026 Gaokao Mathematics (Beijing) — Formalized in Lean

End-to-end, kernel-verified formal proofs of **all 21 problems**, with **zero `sorry`** and **zero `axiom`**.

This project was made by a **junior high school student** **with AI assistance**, as a way to learn formal mathematics and the Lean proof assistant.

**An honest note on AI assistance**: the author was responsible for analyzing the problems, devising the mathematical approach, and checking the results; the AI (WorkBuddy) helped with writing Lean code, constructing proof chains, and debugging. This is **not** a "fully independent" work. However, every conclusion is checked line-by-line by the Lean kernel — whether a proof is valid depends not on the credibility of the AI or the author, but only on the kernel.

Geometry problems use coordinates plus vectors / inner products: the given conditions are taken as hypotheses, while intermediate quantities (derived side lengths, simplified area conditions, determined parameters, etc.) are all derived through kernel-checked proof chains — conclusions are never smuggled in as hypotheses.

[中文版 / Chinese version](README.md)

## Proof status (each problem checked against high-resolution images of the original exam paper)

All 21 problems are proved end-to-end. All 23 Lean files pass kernel verification individually (exit code 0, zero warnings).

| Problem | End-to-end content |
|---|---|
| 1–7 | Sets, modulus of a complex number, hyperbola, binomial coefficient, monotonicity of an odd function, vector extremum, necessary/sufficient conditions |
| 8 | Translation symmetry yields φ solution set {π/3, π, 5π/3}, count 3 |
| 9 | Group-partition inequality |
| 10 | From four side lengths, triangle inequality + inner-product identity give cos∠ABC ∈ [5/16, 73/80] |
| 11 | Line–circle tangency condition |
| 12 | From S₆=6a₆+30 and Sₙ≤S₅, derive d=−2 and 8≤a₁≤10 |
| 13 | Formalize lg directly with `logb 10`; from lg2≤y<3lg2 derive 700≤f<4900 |
| 14 | From six edge lengths, solve vertex coordinates; cross product / scalar triple product give area √3 and volume 2√3/3 |
| 15 | All four claims ①②③④ about f(x)=\|x²−cos x−c²\| proved |
| 16 | ω=2, φ=π/3, and decreasing intervals [π/12+kπ, 7π/12+kπ] |
| 17 | Probabilities 4/5, 6/625; weighted comparison of three sample variances: left < middle < right |
| 18 | DE ∥ plane proved analytically; EP ∥ B₁C₁ and PA=PD uniquely determine P; cosine of dihedral angle 2/3 |
| 19 | Ellipse b²=3; line substitution, Vieta, Q-collinearity, area simplification yield k=±√2/4 |
| 20 | Tangent line gives m=2, n=1; f′ has exactly two zeros and f exactly two extrema; (3) uniqueness of intersection (`Q20full3.lean`) |
| 21 | A1/A2 decisions; property P gives at most 12 ones in a 5×4 grid, with a construction reaching 12; rank-1 outer product (`Q21full3.lean`) |

## Directory

```
gaokao2026/
├── FullProofs/          # end-to-end proofs (main deliverable, 23 files)
│   ├── Q01.lean … Q21.lean
│   ├── Q20full3.lean    # problem 20(3): uniqueness of intersection
│   └── Q21full3.lean    # problem 21(3): cᵢⱼ recursion
├── Statements.lean      # Lean statements of all 21 problems
├── VerifyFinal.lean     # early strict Mathlib proofs
├── Q1toQ15.lean         # early core `grind` proofs (41 theorems)
├── Q15.lean Q16.lean Q18.lean Q19.lean Q20.lean Q5mono.lean
├── lakefile.toml        # Mathlib dependency lock
├── lean-toolchain       # Lean version lock
├── README.md            # Chinese version
└── README_EN.md         # English version
```

## Reproduction

Requires Lean 4.37.0-rc1 and Mathlib (locked at commit `1ebec2bd369461e7029b8b89e71f1a38fdf48e92`).

```bash
cd gaokao2026
lake update
lake exe cache get     # optional: download precompiled Mathlib
for f in FullProofs/*.lean; do lake env lean "$f" || exit 1; done
```

If `lake update` cannot reach GitHub, use a mirror:

```bash
git config --global url."https://mirror.sjtu.edu.cn/git/lean4-packages/".insteadOf https://github.com/leanprover-community/
```

## Source and errata

Problems and answers were taken from high-resolution page images of the official exam PDF and checked character by character. Three errors in circulated online "recall" versions were found:

- Problem 4 asks for the coefficient of $x^2$ in $(a-\sqrt{x})^7$ (not $(a-x)^7$), so $35a^3=280$
- Problem 15's claim ③ has interval $(-1,2]$, and $f(x)=|x^2-\cos x-c^2|$
- Problem 18 has $BB_1=\sqrt2$ (not 2); problem 21's grid A2 entries follow the original image

The original exam PDF is not distributed in this repository.

## Formalization highlights

- **Problem 10**: write cos∠ABC as a ratio of vector inner products; triangle inequality gives AC∈[2,4], expanding ‖u−v‖² gives the law of cosines, substitution yields the range.
- **Problem 14**: choose base coordinates so BD=BC=2 and DC=2√3 hold automatically; solve A's coordinates from AB²=AC²=AD²=8 to get height 2; cross product for area, scalar triple product for volume.
- **Problem 17(3)**: compute variances of the three group midpoints weighted by frequencies 40/60/60/32/8; exact values 20949/100 < 21841/100 < 22765/100.
- **Problem 19**: substitute line into ellipse for a quadratic, use Vieta and Q's collinearity to eliminate coordinates, reduce the area difference to |k²−1|=(4k²+3)/4, giving k=±√2/4.
- **Problem 20**: solve tangent slope + point-on-line for m=2, n=1 (using n∈Z to exclude a branch); f′ is unimodal and changes sign at both ends, so it has exactly two zeros; Fermat's theorem gives exactly two extrema.
- **Problem 21(3)**: set $c_{ij}=a_{ij}a_{i,j+1}$; row distance 3, column distance 1 gives $c_{i+3,j}=c_{ij}$, row distance 4 / column distance 2 and row distance 1 / column distance 3 give equal c values across rows per column, column recursion telescopes to $a_{ij}=a_{i1}a_{1j}$.

The `propP` in `Q21.lean` / `Statements.lean` uses the absolute value of an Int difference
`Int.natAbs ((i:Int)-(p:Int))`, matching the original $||i-p|-|j-q||=2$.

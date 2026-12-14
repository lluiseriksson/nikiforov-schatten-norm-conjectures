# Resolution of Nikiforov's Section 4 Schatten p-Norm Conjectures (p > 2)

Verification artifacts, Lean 4.36.0 formalization, and manuscript for the resolution of the four Section 4 Schatten p-norm conjectures (p > 2) posed by V. Nikiforov in *"Beyond graph energy: Norms of graphs and matrices"*, Linear Algebra and its Applications **506** (2016), 82 to 138 (`arXiv:1510.02850`).

## Main Results

1. **Complete Global Proof of Conjecture 4.28 (Theorem 1):** For every integer $n \ge 2$, every real $p > 2$, and every simple graph $G$ of order $n$ with $G \ne K_n$, $\|G\|_p < \|K_n\|_p$. The proof is completely self-contained and closed-form, combining Stanley's bound for $\bar{m} \ge (n-1)/2$ with Hong's bound, a truncated spectral excess function $f_p(t) = \max(0, |t|^p - t^2)$, rank-one Cauchy interlacing on $A(G) = J_n - (I_n + A(\overline{G}))$, a componentwise positive-eigenvalue count, and $(3/5, 2/5)$ weighted AM-GM.
2. **Definitive Refutation and Exact Bipartite Phase Transition for Conjecture 4.27 (Theorem 2):** Refuted for every size $2 \le m \le 17$ on an exact interval $p \in (2, p_*(m))$ by stars $K_{1,m}$ (including even integer $p = 4$ at $m = 2$, exact equality $18 = 18$ at $m = 3, p = 4$ refuting the uniqueness claim, $p = 3$ at $m = 4$, and triangular numbers $m \in \{3, 6, 10, 15\}$). Conversely, every bipartite graph of size $m \ge 18$ strictly satisfies Conjecture 4.27 for all $p > 2$.
3. **Resolution of Conjecture 4.42 (Theorem 3):** Proved for $r = 2$ (all $n \ge 2$, all $p > 2$) with corrected equality characterization $A = D_1 A(T_2(n)) D_2$; proved for all $r \ge 2$, all $n \ge r$, and all even integers $p = 2k$ ($k \ge 1$); and definitively refuted for $r = 3$, $r = 4$ (both real and complex skew-symmetric families, plus exhaustive exact classification of all $2^{12} = 4096$ real zero-diagonal $4 \times 4$ matrices with off-diagonal entries in $\{\pm 1\}$), and $r = 5$ (via a 12th-root-of-unity skew-symmetric matrix with closed-form Pfaffians) for **every** order $n \ge r$.
4. **Partial Resolution of Conjecture 4.48 (Theorem 4):** Proved for $r = 2$ (all $p > 2$), all $r \ge 2$ at all even integers $p = 2k$ via combinatorial Robin Hood walk pairing, and complete tripartite graphs for $n = 3k$ and all $p \ge 4$, alongside an exact counterexample showing that squared singular values of complete $r$-partite graphs fail weak majorization under Robin Hood transfers ($K_{15,13,9} \to K_{14,13,10}$).

## Verification Layers

- **Layer 1 (`verify/verify_zero_float.py`):** AST `(0, 0, 0)` zero-float exact rational, cyclotomic $\mathbb{Q}(\sqrt{3}, i)$, and certified rational-interval verifier (`ZERO_FLOAT_ALL_PASS`).
- **Layer 2 (`verify/hp_check.py`):** Independent 55-digit arbitrary-precision `mpmath` verifier (`HP_ALL_PASS`).
- **Layer 3 (`tests/test_verification.py`):** `pytest -W error` test suite with adversarial negative controls.
- **Layer 4 (`lean/`):** `Init`-only Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, axioms $\subseteq \{\text{propext}, \text{Quot.sound}\}$).
- **Layer 5 (`paper/main.tex`):** Self-contained manuscript compiled to `paper/main.pdf`.

## License

MIT License (see `LICENSE`).

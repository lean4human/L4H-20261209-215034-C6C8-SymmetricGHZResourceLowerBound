# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    De Oliveira–Barbosa–Galvão Conjecture 2 on qubit lower bounds for symmetric GHZ assignments

## Original statement

    For $x\in\{0,1\}^n$, let $C_n^k(x)$ be the XOR of the monomials $\prod_{j\in S}x_j$ over all $k$-element subsets $S$ of $[n]=\{1,\ldots,n\}$. This is the complete symmetric Boolean function of degree $k$.
    
    In non-adaptive measurement-based quantum computation with XOR processing ($\mathrm{NMQC}_\oplus$), a symmetric measurement assignment selects a set of sizes $T\subseteq[n]$ and a real coefficient $a_i$ for each $i\in T$. For each selected size, it uses all subset parities of that size, with the same coefficient for every subset. In units of $\pi$, the resulting function is
    $$
    g(x)=\sum_{i\in T}a_i\sum_{\substack{S\subseteq[n]\\|S|=i}}\left(\bigoplus_{j\in S}x_j\right).
    $$
    The assignment evaluates $C_n^k$ deterministically if $g(x)\in\mathbb Z$ and $g(x)\equiv C_n^k(x)\pmod 2$ for every input $x$. There is one Greenberger–Horne–Zeilinger (GHZ) state qubit per selected parity basis, for a total of $\sum_{i\in T}\binom ni$ qubits.
    
    The conjecture asserts that for each fixed positive integer $k$ there are a real $c>0$ and a natural number $N$, both depending only on $k$, such that for every $n\ge N$ and every symmetric assignment that evaluates $C_n^k$ deterministically,
    $$
    \sum_{i\in T}\binom ni\ \ge\ c\,n^{\lfloor k/2\rfloor-1}.
    $$

## Source or original work

    Michael de Oliveira, Luís Soares Barbosa, and Ernesto F. Galvão, Quantum advantage in temporally flat measurement-based quantum computation, Quantum 8, 1312 (2024), DOI 10.22331/q-2024-04-09-1312, arXiv:2212.03668v4. §4.2, p. 27, Conjecture 2. Complete symmetric functions are defined in §3.1, p. 13, Definition 5 and Eq. (27). The lift and symmetry conditions are in §4.2, pp. 26–27, Definitions 15–16 and Eqs. (70)–(72).

## Definitions and assumptions

    The degree is a fixed positive integer $k$. The selected sizes satisfy $1\le i\le n$. The phase polynomial is a real linear combination of the selected parity layers with no additive constant. The integer value and modulo two congruence are required pointwise, including at the all-zero input. The exponent $\lfloor k/2\rfloor-1$ is an integer and equals $-1$ when $k=1$.

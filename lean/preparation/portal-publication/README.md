# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Two-moment obstruction: a top eigenvector of weight ≤ 1/2 forces σ² ≥ nc²/(n−2) and c ≤ (n−2)/(2(n−1))

## Original statement

    Setup: a correlation matrix is a real symmetric positive semidefinite $n\times n$ matrix $C$ with unit diagonal; $c(C)=\frac{2}{n(n-1)}\sum_{i>j}C_{ij}$ and $\sigma(C)=\sqrt{\frac{2}{n(n-1)}\sum_{i>j}C_{ij}^2-c(C)^2}$. For an orthonormal eigenbasis $Cv_j=\lambda_jv_j$ the weight of $v_j$ is $w_j=\langle v_j,\delta_n\rangle^2$, $\delta_n=(1,\dots,1)/\sqrt n$. $\mathcal G(C)$ means: for every orthonormal eigenbasis and every index $i$ of a maximal eigenvalue, some $j\ne i$ has $w_j>w_i$. Statement: let $n\ge3$ and $C$ a correlation matrix with $c=c(C)>0$, $\sigma=\sigma(C)$. (i) If in some orthonormal eigenbasis a top eigenvector (one for a maximal eigenvalue) has weight at most $1/2$, then $\sigma^2\ge\frac{n}{n-2}c^2$ and $c\le\frac{n-2}{2(n-1)}$. (ii) Consequently $\mathcal G(C)$ implies $\sigma>c$ and $c<1/2$; i.e. $\mathcal G(C)$ is impossible if $\sigma\le c$ or $c\ge1/2$.

## Source or original work

    Mathesis: stepanov-herrmann-guhr-2021-correlation-top-eigenvector-weight, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23927427-resolving-question-iii-5-of-stepanov-herrmann-guhr-arxiv-2104-08966v1-p-7/blob/8ff0191262e9231cb66e4cff034eb4fb36efa4e6/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 3710..4031 sha256 633a33e07e4dea6400922042beb334376bb3b3a13f9d8421e49694ba01016e36
    Mathesis target: mathesis-papers/10.5281-zenodo.23927427-resolving-question-iii-5-of-stepanov-herrmann-guhr-arxiv-2104-08966v1-p-7/direct-ddcfc6412cfa80ca16b408bb
    Source SHA-256: 098be8ad303f92e1ba85f5c9e4056927956fec16ee98cabc48621b9a6151889e
    Target SHA-256: fd794094187b0f4eafa93749ad2f60c528aeb0a999a86798e47a24b2f8609c44
    Public package SHA-256: 37904f3b74fa32777c34486bf71c9dc1ad23a746355601ecc6a932f691573c0a

## Definitions and assumptions

    definitions: Correlation matrix, $c(C)$, $\sigma(C)$, orthonormal eigenbasis, weights $w_j=\langle v_j,\delta_n\rangle^2$ and $\mathcal G(C)$ exactly as in note.tex §1 (see c1).
    
    domains: $n\in\mathbb N$, $n\ge3$; $C$ a real $n\times n$ correlation matrix.
    
    quantifiers: For all $n\ge3$ and all correlation matrices $C$ with $c(C)>0$: (i) if there exist an orthonormal eigenbasis and an index $i$ of a maximal eigenvalue with $w_i\le1/2$, then both inequalities hold; (ii) if $\mathcal G(C)$ then $\sigma(C)>c(C)$ and $c(C)<1/2$.
    
    assumptions: $n\ge3$, $C$ correlation matrix, $c(C)>0$; for (i) a top eigenvector with weight $\le1/2$ in some orthonormal eigenbasis; for (ii) $\mathcal G(C)$.
    
    boundaries: Weight exactly $1/2$ is included in (i). $n=2$ is excluded from the statement (handled separately in the proof).
    
    nonvacuity: The rational example of §5 ($n=16$, $c=23/60$) has top weight $3/7\le1/2$.
    
    prerequisites: Spectral moment identities (trace, Frobenius norm, Rayleigh quotient at $\delta_n$; SHG Lemma II.5) and Cauchy–Schwarz.

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Conjecture 2.2 on a shared recurrence for Motzkin Hankel determinants

## Original statement

    For all positive integers $k,m$ and all weights $t,s\in\mathbb C$, put $r=2^{k+m}$. Do the sequences $a_n=d_m^{(k)}(n,t,0)$ and $b_n=d_m^{(k)}(n,t+s,s)$ satisfy a common homogeneous linear recurrence of order $r$? More precisely, do there exist coefficients $c_0,\ldots,c_{r-1}\in\mathbb C$ such that for every $n\ge 0$,
    $$
    a_{n+r}=\sum_{j=0}^{r-1}c_j a_{n+j},
    \qquad b_{n+r}=\sum_{j=0}^{r-1}c_j b_{n+j}?
    $$

## Source or original work

    Johann Cigler, Some remarks and conjectures about Hankel determinants of polynomials which are related to Motzkin paths, arXiv:2204.09910v4 (2022), DOI 10.48550/arXiv.2204.09910. §2, p. 9, Conjecture 2.2, first sentence.

## Definitions and assumptions

    Let $M_{\ell,k}(t,s)$ be the sum of the weights of all Motzkin paths from $(0,0)$ to $(\ell,k)$ that stay at nonnegative height, for $\ell,k\ge 0$. Each up-step $(1,1)$ and down-step $(1,-1)$ has weight $1$. A horizontal step $(1,0)$ has weight $s$ at height zero and $t$ at positive height. A path's weight is the product of its step weights, with the empty product equal to $1$. For $m,n\ge 0$ define
    $$
    d_m^{(k)}(n,t,s)=\det\bigl(M_{m+i+j,k}(t,s)\bigr)_{0\le i,j<n},
    \qquad d_m^{(k)}(0,t,s)=1.
    $$

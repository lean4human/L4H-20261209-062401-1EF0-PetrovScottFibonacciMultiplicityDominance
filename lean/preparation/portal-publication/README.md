# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Petrov–Scott Conjecture 8.22 on the Fibonacci multiplicity matrix (printed split)

## Original statement

    For each integer $n\ge 1$, let $YF_n$ be the words in the letters $1,2$ whose letter sum is $n$. Index both rows and columns of $\mathbf N_n=(N_{u,v})_{u,v\in YF_n}$ in descending lexicographic order, as in Figure 8. Let $h(w)$ count the letters $2$ in $w$.
    
    Show that $\mathbf N_n$ is upper triangular for every $n\ge 1$. For every $u=u_1\cdots u_r$ and $v=v_1\cdots v_s$ in $YF_n$ with $N_{u,v}\ne 0$, also show that $h(u)=h(v)$ and
    $$\sum_{i=1}^{k}u_i\ge \sum_{i=1}^{k}v_i\qquad (1\le k\le\min(r,s)).$$

## Source or original work

    Leonid Petrov and Jeanne Scott, Random Fibonacci words via clone Schur functions, arXiv:2412.21126v2 (14 August 2025), Conjecture 8.22, p. 47. The conjecture is restated among the future directions in §18. The printed formula for the split is on p. 43.

## Definitions and assumptions

    For a positive composition $\kappa$ of $n$, form $u(\kappa)=\operatorname{Fib}(A(\kappa))$ and $v(\kappa)=\operatorname{Fib}(B(\kappa))$ using Definitions 8.10 and 8.12–8.13. Here $\operatorname{Fib}$ is the inverse of the ribbon row-length map. Let $N(\kappa)$ count noncrossing partitions $\pi$ of $\{1,\ldots,n\}$ with $z(\pi)=\kappa$. The list $z(\pi)$ is $\ell_0,g_1,\ell_1-g_1,\ldots,g_p,\ell_p-g_p$, with the final term dropped if it is zero. As in Eq. (8.1), $\ell_k$ counts positions with $k$ active arcs, and $g_k$ counts positions with a block predecessor of rank $k$ among the active left endpoints in increasing order. An arc $(a,b)$ joins consecutive elements of a block and is active at $i$ when $a<i\le b$. The level $p$ is the largest occupied level.
    
    For indices $u,v\in YF_n$, set $N_{u,v}=N(\kappa)$ if some composition $\kappa$ of $n$ gives $(u(\kappa),v(\kappa))=(u,v)$, and set it to zero otherwise. Use the printed formula in Definition 8.12. For odd composition lengths $m\ge5$, that formula omits the last part in the sum for the first coordinate of $B(\kappa)$, so the split can give $v(\kappa)$ of smaller weight. Such compositions do not contribute an entry indexed by $YF_n\times YF_n$.

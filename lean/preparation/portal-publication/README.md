# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Transfer-matrix representation of the trace array counts

## Original statement

    Let $a^{(m)}_n$ be the number of binary arrays $A\in\{0,1\}^{(n+1)\times m}$ (labeled, open boundary) whose block traces $t_{i,j}=A_{i,j}+A_{i+1,j+1}$ satisfy $t_{i,j}\ne t_{i,j+1}$ for $j<m-2$ and $t_{i,j}\ne t_{i+1,j}$ for $i<n-1$. Let $R=\{0,1\}^m$, $\tau_j(r,s)=r_j+s_{j+1}$ for $0\le j<m-1$, and $S_m=\{(r,s)\in R^2:\tau_j(r,s)\ne\tau_{j+1}(r,s)\text{ for }0\le j<m-2\}$. Let $T_m$ be the 0/1 matrix on $S_m$ with an edge $(r,s)\to(s,t)$ iff $(s,t)\in S_m$ and $\tau_j(r,s)\ne\tau_j(s,t)$ for all $0\le j<m-1$, and $\mathbf1$ the all-ones vector. Then for all $m\ge2$ and $n\ge1$, $a^{(m)}_n=\mathbf1^{\mathsf T}T_m^{n-1}\mathbf1$ (for $m=6$ this is the source's Lemma 2).

## Source or original work

    The cited manuscript, version 2.

## Definitions and assumptions

    $n\ge1$ (and $m\ge2$ for the general-width version stated in Section 4).

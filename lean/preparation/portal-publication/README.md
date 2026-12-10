# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Campbell–Currie–Rampersad equation (11) for reduced abelian complexity

## Original statement

    Let $t=t(1)t(2)t(3)\cdots$ be the Thue–Morse word, where $t(i)$ is the parity of the number of ones in the binary expansion of $i-1$. For a nonempty word $w$, let $\operatorname{red}(w)$ replace each maximal constant run by one copy of its letter. For $m\ge 1$, let $\rho(m)$ be the number of equivalence classes of contiguous length-$m$ factors occurring in $t$. Two factors $v,w$ are equivalent if $\operatorname{red}(v)$ and $\operatorname{red}(w)$ contain the same number of zeros and the same number of ones.
    
    Prove that for every positive integer $n$,
    
    $$
    \left|\rho(4n+2)-\rho(4n)\right|
    =
    \begin{cases}
    0 & \text{if } t(n+1)=t(3n+1),\\
    1 & \text{otherwise}.
    \end{cases}
    $$

## Source or original work

    John M. Campbell, James Currie, and Narad Rampersad. Reduced complexities for sequences over finite alphabets. arXiv:2509.16034v1 (19 September 2025). DOI 10.48550/arXiv.2509.16034. §3 (Conclusion), p. 15, equation (11) and the following paragraph. The definitions are in §1, pp. 2–3, equations (4) and (5). The authors explicitly leave the proof of (11) open in v1.

## Definitions and assumptions

    The factors may start at any position of the infinite word. Letter indices in the displayed equation start at $1$. Both factor lengths $4n$ and $4n+2$ are positive.

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Finite-Interval Winning Probability in Mirror-Step Gambler’s Ruin

## Original statement

    A particle walks on the integer states $0,1,\ldots,N$ until it first reaches $0$ or $N$. From an interior state $x$ it moves to $x-1$ with probability $q_1$, to $x+1$ with probability $q_2$, and to $N-x$ with probability $p$. When moves lead to the same state, add their probabilities.
    
    Give a closed formula, uniform in $N,x,q_1,q_2,p$, for the probability $f_N(x)$ of reaching $N$ before $0$. Its boundary values are $f_N(0)=0$ and $f_N(N)=1$. Conditioning on the first move gives
    $$f_N(x)=q_1 f_N(x-1)+q_2 f_N(x+1)+p f_N(N-x) \qquad (0<x<N).$$
    
    The Lean target seeks one finite expression built from rational constants and the inputs using arithmetic, square roots, powers with exponents $N$, $x$ or $N-x$, and case distinctions testing whether an expression is zero. The same expression must satisfy the boundary values and the recurrence for every admissible choice of parameters.

## Source or original work

    Lucy Martinez, A symbolic computational approach to the generalized gambler’s ruin problem in one and two dimensions (2024), arXiv:2412.07667v1. Section Five, opening paragraph on page sixteen, the question of a winning probability formula for general transition probabilities.

## Definitions and assumptions

    Let $N$ be any integer with $N\ge 2$ and let the starting state $x$ be any integer with $0<x<N$. The transition probabilities are real and satisfy $q_1,q_2\ge 0$, $0<p<1$, and $q_1+q_2+p=1$. The cases $q_1=0$ and $q_2=0$ are included.

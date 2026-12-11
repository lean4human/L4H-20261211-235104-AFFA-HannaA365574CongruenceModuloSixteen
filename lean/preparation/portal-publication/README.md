# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s modulo sixteen conjecture for OEIS A365574

## Original statement

    The normalized series described below exists. Hanna’s second conjecture asserts that for every such series and every integer $n>1$,
    
    $$a(2^n-2)\equiv 3\pmod{16}.$$
    
    This means that the indicated coefficient equals an integer congruent to $3$ modulo $16$.

## Source or original work

    Paul D. Hanna’s entry A365574 in the On-Line Encyclopedia of Integer Sequences, the second conjecture in the Comments field.

## Definitions and assumptions

    Let $A(x)=\sum_{k\ge 0}a(k)x^k$ be a formal power series in $\mathbb{Q}[[x]]$ with $A(0)=1$. For every integer $r>1$, require
    
    $$[x^{r-1}]\frac{\bigl(1+(r+1)xA(x)\bigr)^r}{A(x)^r}=r(r+2)^{r-2}.$$
    
    Here $[x^j]$ extracts the coefficient of $x^j$. The quotient uses the formal multiplicative inverse of $A(x)^r$, which exists because $A(0)=1$.

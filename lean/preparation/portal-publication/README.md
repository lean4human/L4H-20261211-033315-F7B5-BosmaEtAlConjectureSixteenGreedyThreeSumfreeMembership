# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bosma et al.’s Conjecture 16 on greedy three-sumfree sequences with consecutive last seeds

## Original statement

    For each integer $g\ge 2$, let $S_{1,g,g+1}=(a_n)_{n\ge 1}$ start with $1,g,g+1$. For every $n>3$, take $a_n$ to be the least positive integer greater than $a_{n-1}$ that is not the sum of three distinct earlier terms.
    
    Show that for every positive integer $z$ the following equivalence holds.
    
    $$z\in S_{1,g,g+1}\quad\Longleftrightarrow\quad z\in\{1,2g+1,6g+1\}\quad\text{or}\quad z\bmod(10g+3)\in\bigl([g,2g]\cup[6g+2,7g+1]\bigr).$$
    
    In particular, after the first $g+4$ terms the sequence of residues modulo $10g+3$ has period $2g+1$. Thus $a_{n+2g+1}\bmod(10g+3)=a_n\bmod(10g+3)$ for every $n>g+4$.

## Source or original work

    Wieb Bosma, René Bruin, Robbert Fokkink, Jonathan Grube, Anniek Reuijl, and Thian Tromp, Using Walnut to Solve Problems from the OEIS, Journal of Integer Sequences 28 (2025), Article 25.3.8. Section 5, Conjecture 16 on printed page 18. The greedy rule is on page 16 and the seed notation is on page 17.

## Definitions and assumptions

    The intervals contain all integers between and including their endpoints. Use the least nonnegative residues. Sequence indices start at one.

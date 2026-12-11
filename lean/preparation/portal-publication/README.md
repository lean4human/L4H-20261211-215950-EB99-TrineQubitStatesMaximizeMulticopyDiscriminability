# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do trine states maximize multicopy discriminability among triples of qubit states?

## Original statement

    Let $\tau=(\tau_0,\tau_1,\tau_2)$ be the trine ensemble. The Bloch vectors of these three pure qubit states form an equilateral triangle on a great circle of the Bloch sphere. In the computational basis one can take
    
    $$\omega=\frac{-1+i\sqrt{3}}{2},\qquad
    \lvert\psi_j\rangle=\frac{\lvert 0\rangle+\omega^j\lvert 1\rangle}{\sqrt{2}},\qquad
    \tau_j=\lvert\psi_j\rangle\langle\psi_j\rvert,\qquad j=0,1,2.$$
    
    For a triple $\rho=(\rho_0,\rho_1,\rho_2)$ of qubit states, its $k$-copy discriminability is
    
    $$\operatorname{Discr}_k(\rho)=\max_{(M_0,M_1,M_2)}
    \frac{1}{3}\sum_{j=0}^2\operatorname{Tr}\!\bigl(\rho_j^{\otimes k} M_j\bigr).$$
    
    The maximum ranges over all joint measurements specified below. Is it true that for every positive integer $k$ and every triple $\rho$ of qubit density matrices, allowing both pure and mixed states, the following inequality holds?
    
    $$\operatorname{Discr}_k(\rho)\le \operatorname{Discr}_k(\tau)$$

## Source or original work

    Maria Kvashchuk and coauthors, The most discriminable quantum states in the multicopy regime, arXiv preprint, version three. The question appears on page twenty-one in Section Twelve, question three.

## Definitions and assumptions

    Each label has prior probability $1/3$. Given label $j$, the receiver gets $k\ge 1$ identical copies of $\rho_j$, so the received state is $\rho_j^{\otimes k}$. A qubit density matrix is a complex $2\times 2$ positive semidefinite matrix of trace one.
    
    A joint positive operator valued measure has three effects $M_j$ acting on $(\mathbb C^2)^{\otimes k}$, with $M_j\succeq 0$ for each $j$ and $\sum_{j=0}^{2} M_j=I$, where $I$ is the identity on that space. Outcome $j$ guesses label $j$.

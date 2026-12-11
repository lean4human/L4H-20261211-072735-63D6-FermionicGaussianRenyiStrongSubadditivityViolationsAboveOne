# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strong subadditivity violations for fermionic Gaussian Rényi entropy at every order above one

## Original statement

    For a set of modes \(X\), let \(\Gamma_X\) be the principal submatrix of \(\Gamma\) that retains both Majorana coordinates of each mode in \(X\). For a finite real order \(\alpha>1\), define
    
    $$
    p_t=\frac{1+t}{2},\qquad q_t=\frac{1-t}{2},\qquad
    S_\alpha(\Gamma_X)=\frac12\sum_{t\in\operatorname{spec}(i\Gamma_X)}
      \frac{\log(p_t^\alpha+q_t^\alpha)}{1-\alpha}.
    $$
    
    Count eigenvalues with multiplicity and take the natural logarithm.
    
    Is it true that for every finite real order \(\alpha>1\) there exist a finite number of modes \(n\), a physical fermionic Gaussian covariance \(\Gamma\), and a partition of all its modes into three nonempty sets \(A,B,C\) such that the following strict inequality holds?
    
    $$
    S_\alpha(\Gamma_{A\cup B})+S_\alpha(\Gamma_{B\cup C})
    -S_\alpha(\Gamma_{A\cup B\cup C})-S_\alpha(\Gamma_B)<0.
    $$
    
    The mode number, covariance, and partition may depend on the order.

## Source or original work

    Giancarlo Camilo, Gabriel T. Landi and Sebas Eliëns. Section Four, subsection B, page six, final paragraph after Equation Forty-Nine.

## Definitions and assumptions

    A physical covariance on \(n\) fermionic modes is a real \(2n\times 2n\) matrix satisfying \(\Gamma^{\mathsf T}=-\Gamma\) and \(I-i\Gamma\succeq 0\), where \(I\) is the identity and the order is the Hermitian positive semidefinite order. Each \(i\Gamma_X\) has real spectrum in \([-1,1]\). The endpoints \(t=\pm1\) are allowed, with \(0^\alpha=0\).

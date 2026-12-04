# A second choice of marks

In the independently derived solvable-group argument, the marks were $n!+\nu_2(n)$ for integers $n\ge 4$, where $\nu_2(n)$ is the exponent of $2$ in $n$. The [main paper](../paper/kovacs-8-23.pdf) and [Lean proof](../proof/KovacsForm.lean) instead use $(n+4)!+(\operatorname{unpair}(n))_1$. Each sequence gives an instance of the construction.

To check the shift lemma for the first sequence, let $v$ be a nonzero finitely supported vector with support endpoints $b,c$, put $h=c-b$, and fix $d\ge1$. Choose $n$ arbitrarily large with $\nu_2(n)=h$ and $n\ge d$. Set $N=n!$, so $d\mid N$. For large enough $n$, the interval $[N-h,N+h]$ has exactly one mark, $N+h$. Indeed, every earlier mark is at most $(n-1)!+\log_2 n<N-h$, and every later mark is at least $(n+1)!>N+h$.

In $f(v,T^Nv)$ a coefficient can contribute only if $N+j-i=N+h$ for two indices $b\le i,j\le c$. This forces $i=b$ and $j=c$, giving $f(v,T^Nv)=(-1)^b v_bv_c\ne0$ in $\mathbf F_3$. The sign rule $f(Tv,Tw)=-f(v,w)$ follows directly from the definition of the form. These are the two properties used in the construction of the groups and in the proof excluding sections of each factor. No isomorphism between the pairs arising from the two sequences is required.

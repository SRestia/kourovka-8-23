# Kourovka 8.23 的显式反例

**定理。** 存在两个二生成无限可解群 $A,B$，使得阶为 18 的二面体群是 $A\times B$ 的截面，而 $A$ 与 $B$ 均无此截面。群 $G$ 的截面指某个子群 $S\le G$ 的商群，等价于存在从 $S$ 到该截面的满同态。

L. G. Kovács 于 1982 年第 8 辑提出此题，对两个因子未加有限性条件。[《Kourovka Notebook》第 21 版第 28 页，第 8.23 题](https://arxiv.org/pdf/1401.0300v51#page=28)

A. V. Vasil’ev 与 S. V. Skresanov 证明了两因子都局部有限时的肯定结论。Skresanov 在 2018 年又以有限群的截群性质推广了这一方向，指出难点在于非局部有限的因子。下面给出无限群的显式构造。两个因子都含无限阶移位，因而不属于该文定理的适用范围。[Vasil’ev 与 Skresanov，*Algebra and Logic* 55 (2016), 340–344](https://doi.org/10.1007/s10469-016-9404-7) · [Skresanov，2018，第 306 页](https://doi.org/10.17377/semi.2018.15.027)

本稿的稀疏标记、群乘法以及两个子群与 Lean 所证明的具体反例逐项一致。[独立盲推使用的另一组标记](alternative-marks.md) 使用另一组稀疏标记 $n!+\nu_2(n)$，给出同一方案的另一个实例。两份证明各自排除相应因子的全部子群，未使用也未断言两个实例同构。

全文记
$$
 D=\langle r,s\mid r^9=s^2=1,\ srs^{-1}=r^{-1}\rangle,\qquad R=\langle r\rangle .
$$
构造使两个因子的乘法具有相同的中心修正项。在有相同向量与移位坐标的元素对上，两个中心坐标之差给出到 $D$ 的满同态。在每个因子的移位坐标为零的子群中，立方与交换子都落入同一个三阶子群。利用这个三阶子群，可以排除任意子群到 $D$ 的满同态。

## 1. 一个交替型

令 $F=\mathbb F_3$，$V=\bigoplus_{i\in\mathbb Z}F e_i$，并令 $Te_i=e_{i+1}$。对 $v=\sum_i v_i e_i$，定义 $\chi(v)=\sum_i(-1)^i v_i$。这是满同态，并且 $\chi(T^n v)=(-1)^n\chi(v)$。

为确定所有系数，对 $a,b\in\mathbb N=\{0,1,\ldots\}$ 定义
$$
 p(a,b)=
 \begin{cases}
 b^2+a,&a<b,\\
 a^2+a+b,&a\ge b .
 \end{cases}
$$
当 $\max(a,b)=q$ 时，第一支依次取遍 $q^2,\ldots,q^2+q-1$，第二支依次取遍 $q^2+q,\ldots,(q+1)^2-1$。故 $p$ 是从 $\mathbb N^2$ 到 $\mathbb N$ 的双射，$a,b\le p(a,b)$。记 $p^{-1}(n)=(u_n,w_n)$，并置
$$
 N_n=(n+4)!,\qquad M_n=N_n+u_n,\qquad
 \alpha(m)=\mathbf 1_{\{M_n:n\ge0\}}(m)\in F \quad (m\in\mathbb Z).
$$
这正是用 $(n+4)!+(\operatorname{unpair} n)_1$ 标记稀疏位置，其中下标 $1$ 表示数对的第一分量。

各区间 $I_n=[N_n-n,N_n+n]$ 两两不交且依序向右排列。事实上 $N_n\ge n+4$，而
$$
 N_{n+1}-N_n=(n+4)N_n>2n+1 .
$$
由于 $0\le u_n\le n$，区间 $I_n$ 中唯一的标记位置是 $M_n$。

对 $i<j$ 定义 $f(e_i,e_j)=(-1)^i\alpha(j-i)$，规定 $f(e_i,e_i)=0$，并用反对称性和双线性延拓至 $V\times V$。有限支撑保证每次求和有限。这个交替型满足
$$
 f(T^n v,T^n w)=(-1)^n f(v,w)\qquad(n\in\mathbb Z).
$$

**移位引理。** 对每一个非零 $v\in V$ 和每一个整数 $d\ge1$，存在正整数 $k$ 使 $f(v,T^{kd}v)\ne0$。

**证明。** 令 $b,c$ 分别是 $v$ 支撑的最小、最大下标，置 $h=c-b$ 和 $n=p(h,d)$。于是 $u_n=h$，且 $n\ge h,d$。$N=N_n$ 满足 $N>h$ 与 $d\mid N$，故 $k=N/d$ 是正整数。对 $b\le i,j\le c$，有 $i<N+j$，且 $N+j-i\in I_n$。此系数上的 $\alpha$ 仅当 $N+j-i=M_n=N+h$ 时为 1。等式 $j-i=h$ 强制 $i=b,j=c$，即使 $h=0$ 也成立。因此
$$
 f(v,T^{kd}v)
 =\sum_{i,j=b}^c v_i v_j(-1)^i\alpha(N+j-i)
 =(-1)^b v_bv_c\ne0 .
 \tag{1}
$$

## 2. 同一模 9 环境中的两个因子

写 $C_9=\mathbb Z/9\mathbb Z$ 为加法群，$\operatorname{red}:C_9\to F$ 为模 3 约化。对 $x\in F$，任取整数代表元 $\widetilde x$，定义
$$
 \iota(x)=3\widetilde x\pmod 9,\qquad
 \lambda(x)=6\widetilde x\pmod 9,\qquad
 \beta(v,w)=\lambda(f(v,w)).
$$
前两式与代表元的选取无关，均为加法同态，且 $\iota$ 单射。由于 $2\cdot6\equiv3\pmod9$，有
$$
 \beta(v,v)=0,\quad
 \operatorname{red}(\beta(v,w))=0,\quad
 \beta(v,w)-\beta(w,v)=\iota(f(v,w)).
 \tag{2}
$$

在 $V\times C_9$ 上以
$$
 (v,a)(w,b)=(v+w,\ a+b+\beta(v,w))
$$
定义基群 $P$。结合律由双线性等式
$\beta(v,w)+\beta(v+w,z)=\beta(w,z)+\beta(v,w+z)$ 给出。
单位元是 $(0,0)$，$(v,a)^{-1}=(-v,-a)$。
由 $f$ 的移位公式，$(v,a)\mapsto(Tv,-a)$ 是 $P$ 的自同构。令 $\mathbb Z$ 的生成元按此自同构作用，定义半直积 $E=P\rtimes\mathbb Z$。我们把 $E$ 的元素写成 $(v,a,n)$，则其乘法是
$$
 (v,a,n)(w,b,m)=
 (v+T^n w,\ a+(-1)^n b+\beta(v,T^n w),\ n+m).
 \tag{3}
$$
最后一个坐标给出高度同态 $\operatorname{ht}:E\to\mathbb Z$。

定义两个子群
$$
 A=\{(v,a,n)\in E:\operatorname{red}(a)=0\},\qquad
 B=\{(v,a,n)\in E:\operatorname{red}(a)=\chi(v)\}.
 \tag{4}
$$
两条件的封闭性可直接由式 (3)、$\operatorname{red}\beta=0$ 及 $\chi(T^n v)=(-1)^n\chi(v)$ 验证。逆元为 $(-T^{-n}v,-(-1)^n a,-n)$，同样满足相应条件。

记 $C=\{(0,0,0),(0,3,0),(0,6,0)\}$，它是两个因子的高度零子群中的三阶中心子群。对高度零的 $x=(v,a,0)$、$y=(w,b,0)$，由式 (2)、(3) 得
$$
 x^3=(0,3a,0),\qquad
 [x,y]=xyx^{-1}y^{-1}=(0,\iota(f(v,w)),0).
 \tag{5}
$$
特别地，高度零元素的阶均整除 9。对高度为 $n$ 的 $g\in E$，共轭元 $gxg^{-1}$ 仍处于高度零，其向量坐标是 $T^n v$。这也可从忘掉中心坐标的同态 $E\to V\rtimes_T\mathbb Z$ 读出。

## 3. 直积中的截面

令 $H\le A\times B$ 由两分量在 $V\rtimes_T\mathbb Z$ 中像相同的元素对组成，即
$$
 H=\{((v,a,n),(v,b,n))\in A\times B\}.
$$
定义
$$
 \Phi:H\longrightarrow D,\qquad
 ((v,a,n),(v,b,n))\longmapsto r^{\,b-a}s^n .
$$
乘两个元素对时，式 (3) 中的 $\beta$ 修正项在两分量完全相同。因此若两元素的中心坐标差依次为 $\delta,\varepsilon$，高度依次为 $n,m$，其积的中心坐标差就是 $\delta+(-1)^n\varepsilon$。这与 $r^\delta s^n r^\varepsilon s^m=r^{\delta+(-1)^n\varepsilon}s^{n+m}$ 一致，故 $\Phi$ 是同态。因 $\chi(e_0)=1$，元素对 $((e_0,0,0),(e_0,1,0))$ 映为 $r$，而同步移位 $((0,0,1),(0,0,1))$ 映为 $s$。故 $H/\ker\Phi\cong D$。

## 4. 两个因子均无此截面

设 $X$ 为 $A$ 或 $B$，$S\le X$ 为任意子群。若有满同态 $\psi:S\to D$，令 $U=\ker(\operatorname{ht}|_S)$。因 $S/U$ 同构于 $\mathbb Z$ 的子群，$D/\psi(U)$ 是阿贝尔群。又有 $D'=R$，因为 $D/R$ 是阿贝尔群，而 $[s,r]=r^{-2}$ 生成阶为 9 的 $R$。于是 $R\le\psi(U)$。由式 (5)，$U$ 中元素的阶均整除 9，像不能是反射，故
$$
 \psi(U)=R.
 \tag{6}
$$
由于 $\psi(S)=D$，存在高度非零的 $g\in S$。必要时取其逆元，便可令 $d=\operatorname{ht}(g)\ge1$。

若 $X=A$，则对所有 $(v,a,0)\in U$，条件 $\operatorname{red}(a)=0$ 保证 $3a=0$ 于 $C_9$。所以 $U$ 中每个元素的立方均为单位元，与式 (6) 矛盾。

若 $X=B$，由式 (6) 取 $x=(v,a,0)\in U$ 使 $\psi(x)=r$。因 $\psi(x^3)=r^3\ne1$，由式 (5) 得 $3a\ne0$，进而 $\chi(v)=\operatorname{red}(a)\ne0$，所以 $v\ne0$。同时 $x^3$ 是 $C$ 的生成元。因此 $C\le U$，且 $\psi|_C$ 单射。

将式 (1) 用于此 $v$ 与 $d=\operatorname{ht}(g)$，取 $k\ge1$ 使 $f(v,T^{kd}v)\ne0$。令 $y=g^kxg^{-k}$。$U$ 在 $S$ 中正规，故 $y\in U$，其向量坐标为 $T^{kd}v$。由式 (5) 与 $\iota$ 单射，
$$
 [x,y]=(0,\iota(f(v,T^{kd}v)),0)\in C\setminus\{1\}.
$$
由于 $\psi|_C$ 单射，$\psi([x,y])\ne1$。另一方面，$\psi(x),\psi(y)\in R$ 交换，故 $\psi([x,y])=1$，矛盾。由此排除了从两个因子的任意子群到 $D$ 的满同态。

## 5. 因子的大小与生成元

两个群都包含无限阶移位 $t=(0,0,1)$。在 $A$ 中取 $x_A=(e_0,0,0)$，在 $B$ 中取 $x_B=(e_0,1,0)$。各 $t^i x_A t^{-i}$ 或 $t^i x_B t^{-i}$ 的向量坐标为 $e_i$。在任一因子的高度零子群上，映射 $(v,a,0)\mapsto v$ 的核恰是 $C$：当 $v=0$ 时，两种定义均要求 $a\equiv0\pmod 3$。故这些元素模掉 $C$ 后生成各自完整的高度零子群模 $C$。对 $A$，将式 (1) 用于 $v=e_0,d=1$，得到某个 $[x_A,t^k x_A t^{-k}]$ 生成 $C$。对 $B$，$x_B^3=(0,3,0)$ 生成 $C$。于是 $A=\langle x_A,t\rangle$，$B=\langle x_B,t\rangle$。两者的高度零子群中一切交换子都属于该高度零子群的中心子群 $C$，因而至多二步幂零。两因子再模掉各自高度零子群均同构于 $\mathbb Z$，故两者可解。至此证毕。

本证明使用有限支撑向量、整数移位、显式双线性型和群的初等运算。与本文对应的 Lean 总命题为 $\mathtt{Kovacs823.explicit\_factors}$，原题的否定为 $\mathtt{Kovacs823.counterexample}$。 这个否定在 Lean 的 $\mathtt{Type\ 0}$ 中已成立，其中的具体反例足以否定不加限制的全称问题。两个指定生成元及两个因子的无限性、可解性分别由 $\mathtt{Kovacs823.explicit\_generators}$ 和 $\mathtt{Kovacs823.explicit\_infinite\_solvable}$ 验证。

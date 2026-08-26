# The 53 coefficient equations for \(d^2=0\)

Put \(u_1=x,u_2=y\), and let every displayed index range over \(\{1,2\}\). Write the most general degree-one derivation as

\[
d u_i=\ell_i z+\sum_{a,b}c_i^{ab}u_au_b,
\]

\[
d z=\sum_{a,b,c}t^{abc}u_au_bu_c
+\sum_a\alpha_a u_az
+\sum_a\beta_a zu_a.
\]

All coefficients lie in \(\mathbf F_2\). Consequently every graded Leibniz sign is \(+1\).

## The 24 equations from \(d^2u_i=0\)

For every \(i,a,c\), the coefficients of \(u_az\) and \(zu_c\) are

\[
\ell_i\alpha_a+\sum_qc_i^{aq}\ell_q=0,
\]

\[
\ell_i\beta_c+\sum_pc_i^{pc}\ell_p=0.
\]

For every \(i,a,b,c\), the coefficient of \(u_au_bu_c\) is

\[
\ell_i t^{abc}
+\sum_pc_i^{pc}c_p^{ab}
+\sum_qc_i^{aq}c_q^{bc}=0.
\]

There are \(2(2+2+8)=24\) coefficient slots, exactly \(2\dim A^3\).

## The 29 equations from \(d^2z=0\)

The coefficient of \(z^2\) is

\[
\sum_i\ell_i(\alpha_i+\beta_i)=0.
\]

For every \(a,b\), the coefficients of \(zu_au_b\), \(u_azu_b\), and \(u_au_bz\) are respectively

\[
\sum_i\ell_i t^{iab}+\sum_i\beta_i c_i^{ab}+\beta_a\beta_b=0,
\]

\[
\sum_i\ell_i t^{aib}=0,
\]

\[
\sum_i\ell_i t^{abi}+\sum_i\alpha_i c_i^{ab}+\alpha_a\alpha_b=0.
\]

For every \(a,b,c,d\), the coefficient of \(u_au_bu_cu_d\) is

\[
\sum_i c_i^{ab}t^{icd}
+\sum_j c_j^{bc}t^{ajd}
+\sum_k c_k^{cd}t^{abk}
+\alpha_a t^{bcd}
+\beta_d t^{abc}=0.
\]

The count is \(1+4+4+4+16=29=\dim A^4\). Together with the preceding 24 equations, this gives 53 coefficient equations.

## Connection with the machine encoding

The script orders

\[
A^2=(u_1u_1,u_1u_2,u_2u_1,u_2u_2,z)
\]

and

\[
A^3=(u_1u_1u_1,u_1u_1u_2,u_1u_2u_1,u_1u_2u_2,
u_2u_1u_1,u_2u_1u_2,u_2u_2u_1,u_2u_2u_2,
u_1z,u_2z,zu_1,zu_2).
\]

Thus \(\ell_i\) is the fifth bit in the corresponding \(du_i\) block, the \(c_i^{ab}\) are the first four bits, the \(t^{abc}\) are the first eight \(dz\) bits, \(\alpha_1,\alpha_2\) are the next two, and \(\beta_1,\beta_2\) are the last two.

The production enumerator evaluates these equations indirectly by literal noncommutative word differentiation. Its separate sparse-word implementation cross-checks every accepted assignment, while the pruned enumerator is compared with a full \(2^{22}\)-assignment scan.

# Claim–source matrix

定位采用出版定理号/节号；`role` 区分 source 直接给出的结果与本包的新推论。机器校验使用 claim ID 唯一性。

| Claim ID | 本包主张 | 精确假设/边界 | Primary source locator | role |
|---|---|---|---|---|
| A1-S1 | \(\Theta\to\operatorname{Spec}k\) good，且 locally noetherian good moduli 对任意 algebraic spaces universal | \(\mathbb G_m\) linearly reductive；源 locally noetherian | Alper, *Good moduli spaces for Artin stacks*, Thm. 6.6；AHLH §2.3 | source |
| A1-N1 | 正权中央 1-PS 的 monoid 收缩推出 \([Y/Q]\to\operatorname{Spec}k\) 对任意 algebraic spaces categorical | 有 \(\mathbb A^1\)-action 收缩到一个 \(k\)-点；\([Y/Q]\) locally noetherian | A1-S1 + algebraic spaces 的 fppf descent | new theorem |
| A2-CHECK | Q005 三个 1-PS 对 \(X\) 权均为 \(+1\) | \(\rho(h)=\det(h)^{-1}h^{\otimes3}\)；lift 为 \((tI,t^{-2})\) | 冻结 Q005 群作用公式；本包 symbolic exponent check | imported + check |
| A2-N1 | \([X/H]\)、\([X/G_0]\)、\([X/\widetilde G]\) 的 arbitrary-algebraic-space categorical quotient 都是点 | 任意域、任意 algebraic-space target | A1-N1 + A2-CHECK | new corollary |
| A3-N1 | 三栈均无任意 algebraic-space coarse moduli | coarse 必须区分几何同构类；\(0\) 与 \(T\ne0\) 不同类 | A2-N1；Stacks Project Tag 04A1 的 coarse quotient/orbit-space 定义；Keel–Mori 与 Rydh 的 coarse-space 框架 | new corollary |
| A4-S1 | fppf gerbe 的 isomorphism-class presheaf经 sheafification得到其 algebraic-space base；gerbe fppf-locally为 \([U/G]\) | algebraic gerbe | Stacks Project Tags 06QD、06QH | source |
| A4-N1 | 对 fppf gerbe \(\mathcal E\to\mathcal Y\) 与 algebraic space \(Z\)，\(\operatorname{Hom}(\mathcal Y,Z)\to\operatorname{Hom}(\mathcal E,Z)\) 双射 | target 零截断且为 fppf sheaf | A4-S1 + fppf descent | derived lemma |
| RIG-S1 | normal flat finitely presented inertia subgroup可 rigidify；原栈到 rigidification 是 fppf gerbe，automorphism kernel 是该 subgroup | subgroup normal，不要求 central | AOV, Appendix A, Thm. A.1 | source |
| RIG-BD | ACV 的经典 rigidification 是 central 版本，不能替代本例 normal \(N\) 的 AOV 定理 | \(N\) 在 full group 内不 central | ACV §5.1, Thm. 5.1.5；AOV Appendix A | boundary |
| ADEQ-S1 | reductive/geometrically reductive group作用于 affine 时 quotient 到 invariants 是 adequate | affine action | Alper, *Adequate moduli spaces…*, Thm. 9.1.4 | source |
| ADEQ-S2 | locally noetherian stack 有 adequate moduli 则 closed-point stabilizer geometrically reductive | closed point、locally noetherian | 同上, Prop. 9.3.4 | source |
| ADEQ-S3 | smooth connected affine group geometrically reductive当且仅当 reductive | smooth、connected、affine | 同上, Thm. 9.7.5（一般 component 版 Thm. 9.7.6） | source |
| ADEQ-S4 | geometrically reductive group的 flat finitely presented separated subgroup，若 homogeneous quotient affine，则 subgroup geometrically reductive | subgroup与 quotient满足原定理假设 | 同上, Thm. 9.4.1 | source |
| B1-N1 | full affine stack 不存在到任何 target 的 adequate/good moduli | \(\widetilde G\) 是零点 closed stabilizer；normal \(\mathbb G_a^4\) 是 unipotent radical | ADEQ-S2 + ADEQ-S3 | new application |
| B2-N1 | rigidified affine nullcone到点 adequate all-char、good char-zero、categorical all-char | nullcone affine、中央正权、\(H,G_0\) reductive | ADEQ-S1 + A1-N1；Alper good quotient theorem | new application |
| SS-S1 | char three rank-six \(\mathcal S_1\) locally well-split，从而 linearly reductive | finite flat finitely presented | AOV Prop. 2.6, Def. 2.9, Thm. 2.19；2014 corrigendum boundary | source + imported stabilizer |
| B3-N1 | full semistable stack没有 adequate/good moduli | char \(\ne3\) 时 stabilizer smooth；char \(3\) 时先取 \(Q_{\mathrm{red}}\)，\(Q/Q_{\mathrm{red}}\) finite affine，再用 Matsushima 型下降；reduced identity component含 \(W\) | ADEQ-S2 + ADEQ-S3 + ADEQ-S4 | new application |
| GLUE-S1 | adequate/good Zariski patches 的 gluing 要求 inclusions \(\Theta\)-surjective；在 locally reductive adequate情形 saturated 等价于 \(\Theta\)-surjective | AHLH 的 finite-type/noetherian/affine diagonal等假设 | AHLH Lem. 3.32、Lem. 4.4 | source |
| B4-N1 | semistable open不能与 unstable closed拼成区分两者的 algebraic space | filtration \(a\mapsto aT\) 从 ss 到 \(0\)；inclusion非 \(\Theta\)-surjective | A2-N1 + GLUE-S1 | new application |
| UNIV-BD | adequate moduli 一般只已知对 locally separated 或 Zariski-locally affine diagonal targets universal | 不可写成 arbitrary target 的一般定理 | Alper adequate §7, Thm. 7.2.1；作者在 §7 明说 arbitrary 是 belief | boundary |
| RYDH-BD | geometric quotient 对 algebraic spaces 未必 categorical；strongly geometric + descent条件可给任意 target categorical | Theorem 3.16 的 open/proper/subtrusive 与 target quasi-separated量词必须保留 | Rydh Rem. 2.8、Thm. 3.16、Def. 6.8 | boundary |
| KM-BD | Keel–Mori/Rydh coarse existence要求 finite stabilizer/inertia，不能应用于本例 full infinite inertia | flat locally finitely presented groupoid + finite stabilizer | Keel–Mori main theorem；Rydh Thm. 6.12 | boundary |
| C-LR-S1 | finite LR 可 fpqc 检查；imperfect field 上 splitting可能需 purely inseparable extension | finite flat finitely presented | AOV Prop. 2.6、Lem. 2.11、Rem. 2.12、Thm. 2.19 | source |
| C1-N1 | stabilizer forms 用 \(H^1_{\mathrm{fppf}}(k,\underline{\operatorname{Aut}}(\mathcal S_1))\) | 选定 split model；effective fpqc descent；不可仅用 Galois \(H^1\) | Giraud, chs. III–IV；standard fpqc descent | framework |
| C1-BD | \(k(\tau)/k\) 后一般仍需 adjoining \(\sqrt\kappa\) 才到 \(\mathcal S_1\) | \(\tau^3=t\)、\(\kappa\ne0\)、char \(3\) | 冻结 imperfect-char3 tangent/\(p\)-map 计算 | imported boundary |
| C2-N1 | homogeneous stratum strict \(k\)-orbits为 \(\ker(H^1(k,S)\to H^1(k,H))\)；\(H=\operatorname{GL}_2\) 时为 \(H^1(k,S)\) | 有 \(k\)-rational basepoint、fppf quotient \(H/S\) | Giraud torsor \(H^1\)；Stacks Project torsor/quotient tags 0497、04UV | framework |
| C3-N1 | \(k\)-rational \(T\) 的 residual gerbe是 neutral \(BS_T\)，无需 \(H^2\) obstruction | basepoint确实定义在 \(k\) | gerbe定义 + quotient-stack stabilizer | derived |
| C3-BD | 无 rational basepoint 的 nonneutral gerbe才用 Giraud band/lien 的 nonabelian \(H^2\) | 非阿贝尔 band 时不是普通 group-valued cohomology | Giraud, *Cohomologie non abélienne*, ch. IV | boundary/framework |
| CORR-S1 | AOV corrigendum仅撤销 Lem. 2.14 第二个 Lie proof并修 Prop. 3.6 段落 | 不撤销 Thm. 2.19 或 Appendix A | AOV, *Corrigendum…*, AIF 64 (2014), 945–946 | source hygiene |

## Source independence note

Theorem A1 是本包推理，Alper Theorem 6.6 只提供 \(\Theta\times Y\to Y\) 的 universality；论文并未直接陈述本包的收缩结论。B/C 中标为 `new application`、`framework` 的条目同样不是引用文献中的现成 Q005 定理。

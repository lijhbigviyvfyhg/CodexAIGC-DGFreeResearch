# arXiv:1711.01156v1 定理依赖图与有效性审计

## 图例

- `V`：本次独立复算通过。
- `C`：条件命题；在论文写明的强假设下未发现错误，但未做证明助手形式化。
- `P`：部分成立，必须拆分结论或限制参数范围。
- `X`：原陈述或其应用有反例。
- 实线表示论文中的直接逻辑依赖；红色虚线表示把不满足假设的对象代入条件定理。

```mermaid
flowchart TD
    D21[Definition 2.1\nDG/CY conventions]
    T31[V: Theorem 3.1\nd(x_i)=x_i L]
    D32[Definition 3.2\nA(t), Omega]
    T41[V: Theorem 4.1\nt'=tM]
    C42[V: Corollary 4.2\nzero/nonzero two orbits]
    C43[V: Corollary 4.3\nautomorphism stabilizer]
    P51[X for n>=3: Proposition 5.1\nactual H=S^(2)]
    T52[P: Theorem 5.2\nformal yes; smooth/Gor restricted]
    T62[C: Theorem 6.2\npolynomial H on central degree-2 classes]
    C63[X for n>=3: Corollary 6.3\nclaimed negative CY dimension]
    T64[C: Theorem 6.4\npolynomial H on central degree-1 classes]
    C65[C/V in rank one: Corollary 6.5\ntrivial case, odd iff 0-CY]

    D21 --> T31 --> D32 --> T41
    T41 --> C42
    T41 --> C43
    C42 --> P51 --> T52
    D21 --> T62
    P51 -. invalid polynomiality assumption .-> T62
    T62 --> C63
    C42 --> C63
    D21 --> T64 --> C65

    classDef valid fill:#dff3df,stroke:#257a2e,color:#111;
    classDef conditional fill:#fff4cc,stroke:#967000,color:#111;
    classDef partial fill:#ffe3b3,stroke:#b35b00,color:#111;
    classDef invalid fill:#ffd9d9,stroke:#b32020,color:#111;
    class T31,D32,T41,C42,C43 valid;
    class T62,T64,C65 conditional;
    class T52 partial;
    class P51,C63 invalid;
```

## 核心复算：Proposition 5.1 的正确版本

令非平凡正规形 `A=A(1,0,...,0)`，所以对所有 `i` 有 `d(x_i)=x_1x_i`。若 `f` 是总次数 `q` 的单项式，Leibniz 规则给

```text
d(f) = x_1 f,  q 为奇数；
d(f) = 0,      q 为偶数。
```

多项式环是整环，因此

```text
H^(2q+1)(A) = 0,
H^(2q)(A)   = A^(2q) / x_1 A^(2q-1)
             ≅ k[x_2,...,x_n]_(2q).
```

设 `S=k[x_2,...,x_n]`，则作为带原 cohomological degree 的代数，

```text
H(A) ≅ S^(2) := ⊕_(q≥0) S_(2q),
```

即二次 Veronese 子环。论文列出的所有二次单项式确实生成它，但不自由。若 `m=n-1`、`N=binom(m+1,2)`，则论文所称自由多项式环在 cohomological degree 4 的维数应为 `binom(N+1,2)`，实际维数却是 `binom(m+3,4)`；`m≥2` 时两者不同。最小反例 `n=3` 为

```text
H(A) ≅ k[a,b,c]/(ac-b^2),
a=[x_2^2], b=[x_2x_3], c=[x_3^2].
```

## 逐结论有效范围

| 结果 | 论文陈述 | 审计结论 | 理由 |
|---|---|---|---|
| Theorem 3.1 | 所有微分由 `t` 给出 | `V` | 交换关系稳定性迫使 `d(x_i)=x_iL`，且 `d(L)=L^2`。 |
| Theorem 4.1 | 同构当且仅当 `t'=tM` | `V` | 一次生成元上的任意分次同构即 `GL_n` 基变换，公共线性式按右乘变换。 |
| Corollaries 4.2/4.3 | 两轨道；稳定子自同构群 | `V` | `GL_n` 对非零行向量传递。 |
| Proposition 5.1 | 上同调是二次类上的自由多项式环 | `X`，除 `n≤2` | 正确对象为 `k[x_2,...,x_n]^(2)`；`n≥3` 有二次关系。 |
| Theorem 5.2：formal | 所有参数均 formal | `V` | 零微分显然；非零微分时修正后的 Veronese 子环以 cocycles 嵌入并诱导上同调同构。 |
| Theorem 5.2：homologically smooth | 所有参数均 smooth | 非零微分时仅 `n≤2` 可保留；`n≥3` 为 `X` | `m=n-1≥2` 时 Veronese 锥顶的 embedding dimension `binom(m+1,2)>m`，故奇异；形式拟同构保持完美双模性质。 |
| Theorem 5.2：Gorenstein | 所有参数均 Gorenstein | 非零微分时 `n=1,2` 或奇数 `n` 可保留；偶数 `n≥4` 为 `X` | 对 `m≥2`，`omega_(S^(2))=⊕_q S_(2q-m)`，它当且仅当 `m` 偶为 rank-one shift；`m=0,1` 是低维 Gorenstein 例外。 |
| Theorem 6.2 | central degree-2 polynomial cohomology 推出 `(-m)`-CY | `C` | 显示的 Koszul/Eilenberg–Moore 双模分解及 shift 符号相容；`m=1` 独立核验。 |
| Corollary 6.3 | 每个非平凡例为 `-n(n-1)/2`-CY | `n=1,2` 可由 Theorem 6.2 得；`n≥3` 为 `X` | `H(A)` 不满足 Theorem 6.2 的 polynomial 假设；且此时不 smooth，故不可能 CY。 |
| Theorem 6.4 | central degree-1 polynomial cohomology 的奇偶 0-CY 判据 | `C` | 偶数 obstruction 与奇数 chain isomorphism 的符号相容；rank one 完全独立核验。 |
| Corollary 6.5 | 零微分 polynomial DG algebra 恰在 `n` 奇时 0-CY | `C`；`n=1` 为 `V` | 此处确实满足 Theorem 6.4 的强假设，且不经过错误的 Proposition 5.1。 |

## 断裂传播

错误不是出在微分分类或同构分类，而是出在把“由所有二次单项式生成的子环”升级为“这些生成元代数独立”。传播链为

```text
Proposition 5.1 的 polynomial 误判
  ├─> Theorem 5.2 的 finite global dimension / smooth / all-Gorenstein
  └─> Theorem 6.2 的假设被错误套用
        └─> Corollary 6.3 的所有非平凡例 Calabi–Yau
```

Theorem 6.2 与 Theorem 6.4 本身应与错误应用分开：前者要求真正的 degree-2 polynomial cohomology，后者要求真正的 degree-1 polynomial cohomology。修复 Proposition 5.1 并不会自动否定这两个条件定理。

## 明确排版/引用问题

1. PDF 第 3 页 Theorem D 的 `n` 应为 `m`。
2. PDF 第 12、16 页的 “Theorem 5.1” 应为 Proposition 5.1。
3. PDF 第 14 页 “free resolution (6)” 应为本节此前编号 (5)。
4. PDF 第 20 页 `[Gin]` 应为 Victor Ginzburg，*Calabi-Yau algebras*，arXiv:`math/0612139v3`。

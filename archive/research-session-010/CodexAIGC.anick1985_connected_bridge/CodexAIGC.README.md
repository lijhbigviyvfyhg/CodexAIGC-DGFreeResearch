# Anick 1985 → connected semifree associative DGA：审计冻结包

冻结日期：2026-08-26（Asia/Shanghai）  
研究对象：David J. Anick, *Diophantine Equations, Hilbert Series, and Undecidable Spaces*, Ann. of Math. (2) 122 (1985), 87–112, DOI `10.2307/1971370`。

## 结论先行

本轮**没有取得 Anick 1985 的合法全文**，因而没有逐页或逐定理核验原文，也不能把二手引述当作原文定理。官方期刊页、Crossref、OpenAlex、zbMATH 与 Internet Archive 元数据均已冻结；JSTOR 返回客户端挑战页，ResearchGate 两条公开下载路由返回临时访问限制页，Internet Archive 的期刊卷文件明确为 `printdisabled` 且正文衍生文件为 `private:true`。没有绕过登录、挑战或访问控制。

当前最强安全边界如下：

| 命题 | 状态 | 可登记强度 |
|---|---|---|
| Anick 文章的书目信息 | **已由主来源核实** | Annals 官方页给出作者、卷期、页码、DOI、MR、zbMATH 号。 |
| “Anick Thm. 3.3 以仅含 2、4 维胞腔的 CW 复形为类，并断言其 loop spaces 的同一有理同伦型不可判定” | **仅二手专家引述，且引述者随后自我限定** | MathOverflow 的 Nicholas Kuhn 在 answer 中明确标为 “Thm. 3.3”，但随后评论把结果改述为：对 Anick 的两个有限复形，不能判定其有理同伦群作为分次向量空间是否一致，并坦言不确定这是否回答原问题。两种二手措辞并不自动等价；无原文时，输入编码、构造有效性及原谓词均未核。 |
| 有限 1-reduced simplicial set 的 cobar 给出有限表示、非负、严格 connected 的 semifree associative DGA | **条件性已核实** | 由 Rivera–Zeinalian 的 cobar 公式与 Adams 型定理直接推出；见 `CodexAIGC.theorem_boundary.zh-CN.md`。 |
| Anick Thm. 3.3 可有效归约到上述 DGA 的 quasi-isomorphism 判定 | **OPEN / 未闭合** | 缺少有效输入桥、等价关系的 iff 反射桥，以及 Morita 情形的反射桥。 |
| connected (`A_0=k`) finitely presented semifree associative DGA 的 quasi-isomorphism / derived Morita 判定不可判定 | **不得宣告** | Rivera v3 Remark 5 在引用 Anick 后仍明确把两问列为 open。 |

因此，本包的审计结论不是“证明不可判定”，而是：**Anick 的空间级不可判定性目前只是一个很有希望的输入源；在取得原文并补齐可计算且双向的桥以前，connected associative DGA 的 quasi-isomorphism / derived Morita 问题仍应登记为 OPEN。**

## 包内容

- `CodexAIGC.access_log.zh-CN.md`：合法访问尝试、失败边界、精确重放 URL 和冻结证据。
- `CodexAIGC.theorem_boundary.zh-CN.md`：已核定理、条件引理、三处桥接缺口和禁止外推。
- `CodexAIGC.rivera_page_notes.zh-CN.md`：Rivera v3 两页逐页摘要，以及 Rivera–Zeinalian 的靶向页审读。
- `CodexAIGC.literature_database.json`：来源、可信等级、定位符、支持与不支持的命题。
- `CodexAIGC.verify.ps1`：离线复核关键文本、访问限制证据和 manifest。
- `CodexAIGC.manifest.sha256`：除自身外全部冻结文件的 SHA-256（最后生成）。
- `CodexAIGC.mathoverflow_q487269_answers.json` 与 `CodexAIGC.mathoverflow_q487269_comments.json`：分别冻结 answer 与其后续评论；评论用于进一步降低二手证据强度。
- 其余 `pdf`、`txt`、`json`、`html`、`tar` 文件为合法公开来源或访问失败响应的原始冻结件。三个 `pdftotext` 原始提取件保留页符/字形控制码，人工撰写文件必须为严格 UTF-8 且零控制字符；校验器对两类分别检查。

## 复核

在 PowerShell 中运行：

```powershell
& 'D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.anick1985_connected_bridge\CodexAIGC.verify.ps1'
```

预期输出以 `PASS` 开头。校验器还会拒绝任何不以 `CodexAIGC.` 开头的包内文件。

## 研究纪律

1. `same rational homotopy type of loop spaces` 不自动等同于 `quasi-isomorphic associative chain DGAs`；前者忘掉 loop multiplication，后者保留 Pontryagin/Samelson 信息。
2. “每个对象都能构造一个模型”不足以作不可判定归约；必须有输入上的统一算法，并证明 yes/no 两方向都被保存。
3. derived Morita equivalence 比 quasi-isomorphism 更弱，不能沿用尚未建立的反射论证。
4. 本包没有改动同级或根目录数据库，也没有把任何受限正文保存为全文。

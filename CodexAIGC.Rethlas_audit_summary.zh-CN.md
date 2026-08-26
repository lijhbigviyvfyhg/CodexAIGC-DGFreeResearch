# Rethlas 独立审计与 clean-verifier 证据报告

日期：2026-08-25 至 2026-08-26  
结论：两条 Rethlas 证明链均已获得 `correct`；第二条只承认重新送审的
零控制字符 clean 文本，先前的编码损坏稿保留为负证据。

## 1. 证据边界

Rethlas 在本项目中承担两类独立工作：

1. 从问题陈述重新组织证明，不把主工作区的理论文档当作公理；
2. 编写并执行独立有限审计器，不导入主枚举实现，重新计算轨道与
   Burnside 数据。

它是第三方式的证明与计算审计层，不替代主文档中的定义推导、两套原始
枚举器或 Lean 证书。只有 verifier 明确返回 `correct` 且产物哈希冻结时，
ledger 才使用 `Rethlas-verified` 标签。

## 2. 第一条：标准层、完整 `(1,1,2)` 与 coproduct

问题 ID：`CodexAIGC.dg_free_112_classification`。

初次 verifier run `20260825T150825Z_b1e7bd14495f` 返回 `wrong`，但明确
确认五个主结论本身成立；它找到两个需要修复的文本缺陷：

- crisscross 公式第一项把 `c_j^k` 错抄成 `c_k^j`；
- 一个 lemma 声称任意奇次数 derivation，但证明只覆盖 degree `+1`。

修复后的 run `20260825T152232Z_b1e7bd14495f` 返回 `correct`，
`critical_errors=[]`、`gaps=[]`。它核验了：

- 标准层对偶是结合、一般非交换、可无幺代数；
- `(1,1,2)` 的 22 参数、53 自由词槽和 96 阶完整自同构群；
- nonminimal 两个正规形；
- 1,096 个平方零微分与 80 个 DG 类；
- DG free product、煤代数直和、有限对偶代数直积的 coproduct 字典。

冻结哈希：

| artifact | SHA256 |
|---|---|
| repaired `blueprint_verified.md` | `c5a31a30287d5e791e648c3ec621c667b5bd8f845bbe6de539ec939b321cf43c` |
| independent F2 auditor | `f55b2313bde92c4cf0afae07f7bcf0435a4c2c51475d098f80604bfd41a08527` |
| initial wrong verdict JSON | `ef8477b85e85a7762351375c5f970d7a9ba0cfbc49f56ac0176417effc1a9fb2` |
| repaired correct verdict JSON | `950e84346a289e0e62324ff9fdf5f66c72a0c178b4098c36282ee7aaf8d99b9b` |

## 3. 第二条：minimal Hochschild 分类

问题 ID：`CodexAIGC.dg_free_112_minimal_hochschild`。

Rethlas 独立 auditor 直接在 bit-tensor 模型中重算：

- 28 个 based coassociative `q`；
- 8 个 `GL_2(F_2)` 代数块；
- 1,000 个 minimal square-zero 参数点；
- 78 个完整 DG 轨道；
- 八块贡献 `52,5,2,4,4,5,1,5`；
- Burnside fixed-point sum `7,488=96*78`。

它同时核验实际非幺 bar complex、外部 unitization、左右 character 方向、
二次平移的 coboundary、逆变换基、`Aut(B)` quotient、essential
surjectivity/injectivity，以及带 supported `m_3` 的受限两项
`A_infinity` 包装。

独立计算证书哈希：

| artifact | SHA256 |
|---|---|
| `CodexAIGC.independent_audit.py` | `564838193e084f87ebaf1f671894bdc0d9cd56c439d89e292b1af6d12f934634` |
| `CodexAIGC.independent_audit_certificate.json` | `ceb6341aee31eca736ffa1dd0bb5200bc692aaab63c55990ca58ec566dd13d05` |

## 4. 编码事故、恢复与重新送审

第一份 minimal blueprint 在 rollout 的 JavaScript 双引号字符串中包含未
双写的 LaTeX 反斜杠。V8 求值把 `backslash-v`、`backslash-b`、
`backslash-t` 分别解释为 vertical-tab、backspace、tab，并吞掉其他
identity escapes。第一次 verifier run
`20260825T160318Z_903cce37a123` 虽返回 `correct`，但对应的 payload 本身
不可作为可发布数学文档。

审计采取了保留证据而非静默覆盖的流程：

1. 将损坏稿归档为
   `CodexAIGC.blueprint_verified.encoding-corrupt.20260825T162538Z.md`，
   SHA256 `858ecd953fa0f11ae75c330d9f7eeadbbab5d2f9752c82b33028c2e0d870a524`；
2. 从原始 rollout
   `rollout-2026-08-25T23-41-24-01a03995-5c34-7601-9d96-108359e64c1b.jsonl`
   的 ordinal 265 直接恢复 tool-call 原文；
3. preflight 确认 24,698 个字符、256 对 inline math delimiters、40 对
   display math delimiters、零非法控制字符；
4. 将 clean SHA256
   `d4a485bb25400a719962c5e5b6d46c05fb5ad019d93c9ffd35696d628db59504`
   单独送入新的 verifier；
5. clean run `20260825T162539Z_903cce37a123` 返回 `correct`，零 error、
   零 gap；verification JSON SHA256
   `9799efd5065850dd253af99187b7b9428b9a1ab8bb793808daaa93874de9709a`；
6. 只有该 clean 文本被发布回 `blueprint_verified.md`。

因此，ledger 中的第二条 `Rethlas-verified` 声明只指向 clean hash
`d4a485...9504`，不指向编码损坏但数学 verifier 曾接受的旧 payload。

## 5. 可复现文件

Rethlas 结果目录：

`D:\CS rival\CodexAIGC.RethlasDGFreeClassification\agents\generation\results\CodexAIGC.dg_free_112_minimal_hochschild`

前缀化的发布稿为 `CodexAIGC.blueprint_verified.clean.md`；它与 Rethlas
内部标准名 `blueprint_verified.md` 字节相同，SHA256 均为 `d4a485...9504`。

clean verifier 结果：

`D:\CS rival\CodexAIGC.RethlasDGFreeClassification\agents\verification\results\20260825T162539Z_903cce37a123\verification.json`

编码审计与恢复工具位于 `CodexAIGC.rethlas_encoding_audit/`：

- `CodexAIGC.audit_rethlas_markdown.ps1`：扫描控制字符和数学 delimiter；
- `CodexAIGC.recover_blueprint_from_rollout.ps1`：从指定 rollout ordinal
  确定性恢复原始 patch；
- `CodexAIGC.clean_reverify_workflow.ps1`：归档旧稿、preflight、提交 clean
  verifier、核对 verdict 并发布。

Rethlas 结果目录中的
`CodexAIGC.clean_reverification_receipt.20260825T162538Z.json` 记录源 rollout、
两个 run、全部关键哈希和发布路径。

编码审计 manifest SHA256 为
`31bad23a99e80b0ce62437062b4f4b0ceacd882c120799935ba69f651c8727e2`；
详细中文审计报告 SHA256 为
`271dcc399e1b3878071264aaff9ada525e6a4dce4204cedb682df7910180c9b8`。

复跑独立 finite auditor：

```powershell
python "D:\CS rival\CodexAIGC.RethlasDGFreeClassification\agents\generation\results\CodexAIGC.dg_free_112_minimal_hochschild\CodexAIGC.independent_audit.py" --check-only
```

## 6. 审计结论

两条 clean Rethlas 证据链支持本阶段核心结果，同时也展示了为何需要对
模型生成的 proof artifact 本身做字节级审计：数学 verifier 的
`correct` 不能自动保证 Markdown 的编码完整性。此后所有 Rethlas
发布流程应把“零非法控制字符、delimiter 成对、提交 hash 等于发布 hash”
作为 verifier verdict 之外的强制门槛。

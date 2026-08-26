# Rethlas 第二轮 blueprint 编码事故审计与 clean 复核

日期：2026-08-26

对象：CodexAIGC.dg_free_112_minimal_hochschild

## 结论

第二轮 Rethlas 的数学证明后来通过了严格复核，但第一次发布的
blueprint_verified.md 不是可接受的 Markdown 原文。它在生成时经过了
JavaScript 字符串转义，导致大量 LaTeX 反斜杠丢失并混入控制字符。

损坏文件已经按原字节保留，不作覆盖；从 Codex rollout 的 ordinal 265
无损恢复出的 clean 原文已经单独送入 verifier。clean-only run
20260825T162539Z_903cce37a123 返回 correct，critical errors 与 gaps 均为 0。
当前标准发布文件与 CodexAIGC. 前缀副本均为 clean 文件。

## 损坏范围

第一次发布文件的 SHA-256 为：

    858ECD953FA0F11AE75C330D9F7EEADBBAB5D2F9752C82B33028C2E0D870A524

它含 17 个禁用 C0 控制字符：

- U+000B vertical tab：12 个，位于第 5、131、139、257、309、312、
  341、390、400、407、507、507 行；
- U+0008 backspace：2 个，位于第 159、186 行；
- U+0009 tab：3 个，位于第 333、392、461 行。

因此，若只计非空白控制字符则为 14 个；本审计的严格门禁也把 3 个 tab
计入，总数为 17。

其他量化信号同样显示损坏并非局部：

| 指标 | 损坏稿 | clean 稿 |
|---|---:|---:|
| UTF-8 bytes | 24134 | 24710 |
| 反斜杠 | 546 | 1122 |
| inline math 分隔符对 | 3 | 256 |
| display math 分隔符对 | 40 | 40 |
| 禁用控制字符 | 17 | 0 |

损坏样例包括 U^ 后的 vertical tab 加 ee（原意为 U^\vee）、
backspace 加 eta（原意为 \beta）、tab 加 au（原意为 \tau）以及
tab 加 imes（原意为 \times）。此外，许多未形成控制字符的命令也丢失了
反斜杠，例如 inline math 分隔符与 operatorname。

## 根因

Codex rollout 文件

    C:/Users/Administrator/.codex/sessions/2026/08/25/rollout-2026-08-25T23-41-24-01a03995-5c34-7601-9d96-108359e64c1b.jsonl

的 ordinal 265 保存了生成代理的原始 custom_tool_call。代理把整份
apply_patch 载荷放进 JavaScript 双引号字符串：

    const patch = "...";
    text(await tools.apply_patch(patch));

但没有把每个 LaTeX 反斜杠都双写。V8 求值时：

- 未知的 identity escape 丢掉反斜杠；
- \v、\b、\t 分别被解释成 vertical tab、backspace、tab；
- 已正确双写的 display math 反斜杠则保留下来。

因此事故发生在 apply_patch 接收补丁之前，而不是 UTF-8 解码、
Rethlas verifier 或 Markdown 渲染阶段。第一次 verifier run
20260825T160318Z_903cce37a123 收到的正是损坏 payload；它能从上下文推断
数学含义并返回 correct，但该 verdict 不能证明另一个 clean 文件已被核验。

## 无损恢复方法

恢复脚本读取 ordinal 265 中尚未经过 V8 求值的 JavaScript 源文本。它只
解码补丁传输层确定存在的三类 escape：

1. 后继为补丁行前缀加号或星号的反斜杠 n，恢复为换行；
2. 反斜杠双引号，恢复为双引号；
3. 双反斜杠，恢复为单反斜杠。

其他反斜杠序列全部按原样保留，所以 \vee、\beta、\tau、\times 与
inline math 分隔符不会再由 JavaScript 解释。恢复结果具有确定哈希：

    D4A485BB25400A719962C5E5B6D46C05FB5AD019D93C9FFD35696D628DB59504

独立恢复命令为：

    pwsh -NoProfile -File "D:/CS rival/CodexAIGC.DGFreeResearch/CodexAIGC.rethlas_encoding_audit/CodexAIGC.recover_blueprint_from_rollout.ps1" -RolloutPath "C:/Users/Administrator/.codex/sessions/2026/08/25/rollout-2026-08-25T23-41-24-01a03995-5c34-7601-9d96-108359e64c1b.jsonl" -OutputPath "D:/CS rival/CodexAIGC.DGFreeResearch/CodexAIGC.rethlas_encoding_audit/CodexAIGC.recovered_blueprint_candidate.md"

严格字节门禁命令为：

    pwsh -NoProfile -File "D:/CS rival/CodexAIGC.DGFreeResearch/CodexAIGC.rethlas_encoding_audit/CodexAIGC.audit_rethlas_markdown.ps1" -Path "CLEAN_FILE" -ExpectedSha256 "D4A485BB25400A719962C5E5B6D46C05FB5AD019D93C9FFD35696D628DB59504" -MinimumInlinePairs 200 -ExpectedDisplayPairs 40 -Check

## archive、restore 与只启动 verifier 的工作流

CodexAIGC.clean_reverify_workflow.ps1 实施以下事务：

1. 若发现同一 problem id 的 generation 或 verification 进程仍运行，则拒绝执行；
2. 验证 verifier 的 GET /health；
3. 从 ordinal 265 恢复 clean candidate，并检查确定哈希、控制字符与分隔符；
4. 把旧 blueprint_verified.md 或 blueprint.md 移到同目录、带
   CodexAIGC. 前缀且带 UTC 时间戳的 archive 文件，不覆盖证据；
5. 把 clean candidate 恢复为 blueprint.md，再次过门禁；
6. 直接 POST http://127.0.0.1:28091/verify，只启动 verification agent，
   不 resume 或 spawn generation agent；
7. 仅当 canonical verification.json 为 correct 且 errors/gaps 都为空时，
   才把 clean draft 发布为 blueprint_verified.md；
8. 写入带 CodexAIGC. 前缀的 receipt，冻结输入 proof 哈希、archive 哈希、
   verifier run id 与 verification JSON 哈希。

本次已执行的入口为：

    pwsh -NoProfile -File "D:/CS rival/CodexAIGC.DGFreeResearch/CodexAIGC.rethlas_encoding_audit/CodexAIGC.clean_reverify_workflow.ps1" -RepositoryRoot "D:/CS rival/CodexAIGC.RethlasDGFreeClassification" -RolloutPath "C:/Users/Administrator/.codex/sessions/2026/08/25/rollout-2026-08-25T23-41-24-01a03995-5c34-7601-9d96-108359e64c1b.jsonl"

该入口不应对已经最终化的目录无目的重复运行；重复运行会有意归档当前
clean 发布件并创建新的 verifier run。

## clean verifier 结果

- run id：20260825T162539Z_903cce37a123；
- verdict：correct；
- critical errors：0；
- gaps：0；
- submitted proof SHA-256：
  D4A485BB25400A719962C5E5B6D46C05FB5AD019D93C9FFD35696D628DB59504；
- clean verification JSON SHA-256：
  9799EFD5065850DD253AF99187B7B9428B9A1AB8BB793808DAAA93874DE9709A。

当前 clean 标准发布文件：

    D:/CS rival/CodexAIGC.RethlasDGFreeClassification/agents/generation/results/CodexAIGC.dg_free_112_minimal_hochschild/blueprint_verified.md

当前 CodexAIGC. 前缀 clean 副本：

    D:/CS rival/CodexAIGC.RethlasDGFreeClassification/agents/generation/results/CodexAIGC.dg_free_112_minimal_hochschild/CodexAIGC.blueprint_verified.clean.md

保留的损坏证据：

    D:/CS rival/CodexAIGC.RethlasDGFreeClassification/agents/generation/results/CodexAIGC.dg_free_112_minimal_hochschild/CodexAIGC.blueprint_verified.encoding-corrupt.20260825T162538Z.md

## 后续预防

生成 LaTeX 补丁时，不应把未经全量 escape 的 Markdown 放进普通
JavaScript 字符串。可使用经过审计的 raw 载荷机制，或在 verifier 调用前
强制运行本报告的字节门禁。verification API 也可增加输入拒绝规则：
strict UTF-8、禁止除 CR/LF 外的 C0 字符、数学分隔符平衡，并记录提交 proof
的 SHA-256。这样 verifier verdict 与最终发布字节可形成可追踪的一一对应。


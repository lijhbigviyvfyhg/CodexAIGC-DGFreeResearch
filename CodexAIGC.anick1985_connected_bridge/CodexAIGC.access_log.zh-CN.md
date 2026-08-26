# 合法访问与取证日志

日期均为 2026-08-26；原始响应保存在本目录，时间戳可由文件系统与 manifest 复核。本日志只记录正常公开 HTTP/API 访问；没有登录、验证码自动化、cookie 借用、付费墙规避或 Internet Archive `printdisabled` 绕过。

## Anick 1985

| 来源 | 正常访问目标 | 结果 | 冻结证据 | 边界 |
|---|---|---|---|---|
| Annals of Mathematics 官方页 | `https://annals.math.princeton.edu/1985/122-1/p04` | 成功；页面含作者、题名、卷 122、期 1、页 87–112、DOI、MR 0799253、zbMATH 0584.13012。 | `CodexAIGC.annals_anick1985_metadata.html`，关键行 111–137。 | 只核书目；页面未提供可取正文。 |
| Crossref API | DOI `10.2307/1971370` | 成功；书目与 JSTOR 主落地页。 | `CodexAIGC.crossref_anick1985.json` | 无全文。Crossref 的 `page` 字段只给首面 87，完整页码以 Annals/zbMATH 为准。 |
| OpenAlex API | Work `W2333559045` | 成功；`open_access.is_oa=false`、`oa_status=closed`、`any_repository_has_fulltext=false`、`has_fulltext=false`、`best_oa_location=null`。 | `CodexAIGC.openalex_anick1985.json` | 索引数据，不是全文；重建摘要不是作者原始摘要，不能代替定理原文。 |
| zbMATH Open API | `https://api.zbmath.org/v1/document/0584.13012` | 成功，HTTP/API 状态 200；Ralf Fröberg 书评概述 Anick 用 graded Hopf algebras 编码 Diophantine equations，并得到复杂的 local rings 与 loop spaces。 | `CodexAIGC.zbmath_anick1985.json` | 专家书评，可信二手来源；没有给 Thm. 3.3 的完整陈述或证明。 |
| JSTOR 正文路由 | `https://www.jstor.org/stable/pdf/1971370.pdf` | HTTP 200，但 `Content-Type: text/html; charset=utf-8`，正文为 `<title>Client Challenge</title>`，不是 PDF。 | `CodexAIGC.jstor_pdf_access_response.html`，行 17。 | 到此停止；没有执行挑战或登录。 |
| Internet Archive 期刊卷 | `https://archive.org/metadata/sim_annals-of-mathematics_1985-07_122_1` | HTTP 200，`Content-Type: application/json`；`access-restricted-item:true`，collection 含 `printdisabled`；PDF、DjVu text/XML、JP2 ZIP 均为 `private:true`。 | `CodexAIGC.internet_archive_issue_metadata.json` | 只保留公开元数据，未请求私人正文文件。 |
| ResearchGate 公共路由 | 见下方“精确重放矩阵”中的 publication 与两条 direct-PDF 路由 | 三条精确路由均为 HTTP 403、`Content-Type: text/html; charset=UTF-8`，页面为 `ResearchGate - Temporarily Unavailable` / `Access restricted`，并提示登录或注册验证。 | `CodexAIGC.researchgate_access_response.html`；`CodexAIGC.researchgate_legacy_pdf_access_response.html` | 到此停止；没有登录或处理挑战。两个早期冻结响应本身未回显请求 URL，故不能事后把它们一一绑定到两条 direct-PDF 路由；下面记录的是终审时独立重放的精确目标与结果。 |
| MathOverflow API | question 487269 answers API | 成功；answer 487293，答主 Nicholas Kuhn，score 13，明确称其引述为 Anick Thm. 3.3。 | `CodexAIGC.mathoverflow_q487269_answers.json` | 专家二手引述，不是原论文，也没有证明或输入编码细节。 |

### 精确重放矩阵

以下均在 2026-08-26 以普通、未认证的 `curl -L` 请求独立重放；不携带 cookie，不处理挑战。HTTP 状态与内容类型是本次重放结果，网站未来可能变化。

| 目标 | 精确 URL | 终态 | 判读 |
|---|---|---|---|
| JSTOR stable PDF | `https://www.jstor.org/stable/pdf/1971370.pdf` | HTTP 200；`text/html; charset=utf-8`；0 redirect | 客户端挑战 HTML，不是 PDF。 |
| ResearchGate publication | `https://www.researchgate.net/publication/261877702_Diophantine_Equations_Hilbert_Series_and_Undecidable_Spaces` | HTTP 403；`text/html; charset=UTF-8`；0 redirect | `Temporarily Unavailable` / `Access restricted`。 |
| ResearchGate author-upload direct PDF | `https://www.researchgate.net/profile/David-Anick/publication/261877702_Diophantine_Equations_Hilbert_Series_and_Undecidable_Spaces/links/00463535cf479edb39000000/Diophantine-Equations-Hilbert-Series-and-Undecidable-Spaces.pdf` | HTTP 403；`text/html; charset=UTF-8`；0 redirect | 同类访问限制 HTML，不是 PDF。 |
| ResearchGate alternate legacy direct PDF | `https://www.researchgate.net/publication/261877702_Diophantine_Equations_Hilbert_Series_and_Undecidable_Spaces/links/00463535cf479edb39000000/Diophantine-Equations-Hilbert-Series-and-Undecidable-Spaces.pdf` | HTTP 403；`text/html; charset=UTF-8`；0 redirect | 同类访问限制 HTML，不是 PDF。 |
| Internet Archive metadata | `https://archive.org/metadata/sim_annals-of-mathematics_1985-07_122_1` | HTTP 200；`application/json`；0 redirect | 公开元数据；正文文件条目标记 private。 |

可用如下只读命令重放单个目标：`curl.exe -sS -L -o NUL -w "HTTP=%{http_code} TYPE=%{content_type} URL=%{url_effective}" <URL>`。这补足了终审后的可复现性；两个早期 ResearchGate HTML 响应与两条 direct-PDF URL 的逐文件配对仍不可恢复，故不作虚假绑定。

### 未取得全文的结论

本轮可审计证据同时表明：官方落地页无公开正文、主索引标记 closed/no fulltext、IA 正文为私人 `printdisabled` 文件、JSTOR 与 ResearchGate 均要求通过访问挑战。因此状态冻结为 **LEGAL FULL TEXT NOT OBTAINED**。这不是“论文不存在”，也不是声称所有图书馆途径都穷尽；它只说明本轮没有一个可合法、无认证下载并审读的全文副本。

## 合法取得并审读的桥接文献

| 文献 | 公开入口 | 本地文件 | 审读范围 |
|---|---|---|---|
| Manuel Rivera, *Undecidability of the quasi-isomorphism problem for semi-free dg algebras via the cobar construction*, arXiv:2607.09667v3 | `https://arxiv.org/abs/2607.09667` | `CodexAIGC.rivera_2607.09667v3.pdf`、`.txt`、`.source.tar` | 全文 2 页；逐页审读。 |
| Manuel Rivera and Mahmoud Zeinalian, *Cubical rigidification, the cobar construction, and the based loop space*, arXiv:1612.04801 | `https://arxiv.org/abs/1612.04801` | `CodexAIGC.rivera_zeinalian_1612.04801.pdf`、`.txt` | 靶向审读 pp. 2–3, 16, 22；核 cobar 与 loop chains、1-reduced 条件。 |
| Ciprian Manolescu and David Rozenblyum, *Undecidability of the quasi-isomorphism problem for DGA*, arXiv:2605.08122 | `https://arxiv.org/abs/2605.08122` | `CodexAIGC.manolescu_rozenblyum_2605.08122.pdf`、`.txt` | 靶向核查 degree-zero generators；只作 Rivera 边界的独立侧证。 |

## 二手 Thm. 3.3 的精确出处与可信等级

- 出处：MathOverflow answer 487293 (`https://mathoverflow.net/a/487293`)，答主 Nicholas Kuhn；冻结 API item 的 `answer_id=487293`、`score=13`。
- 其陈述（此处意译而非冒充原文）：令 `C` 为胞腔维数限于 2 和 4 的 CW 复形类；不存在一个总算法，在给定 `X,Y∈C` 时判定 `ΩX` 与 `ΩY` 是否具有相同有理同伦型。
- 后续限定：同一答主在 comment 1270546 改述为“给定 Anick 的两个有限复形，不能判定其有理同伦群作为分次向量空间是否一致”，并明确说不确定这是否回答原问题；HJRW 的 comment 1270562 另称构造输出总是 simply connected。评论 API 精确入口为 `https://api.stackexchange.com/2.3/answers/487293/comments?site=mathoverflow&filter=withbody`，冻结于 `CodexAIGC.mathoverflow_q487269_comments.json`。
- 可信等级：**B- / 专家二手、可精确追踪，但 answer 与后续自我限定的谓词不可无证明混同，且均未由主文本复核**。
- OpenAlex 的重建摘要另外称“两 个有限、单连通 CW 复形”，可作 C 级范围侧证；由于它是索引重建而不是作者摘要，不能用来擅自向二手定理陈述加入 `finite`，也不能确认 Thm. 3.3 的输入编码。
- zbMATH 书评（Ralf Fröberg）可靠地侧证 Diophantine 编码、graded Hopf algebra 与 loop-space Poincaré series 的主题，但没有侧证 Thm. 3.3 的逐字陈述。

## 原始提取件的控制字符隔离

人工撰写的 Markdown、JSON 数据库、PowerShell 校验器与 manifest 必须是严格 UTF-8，且除 TAB/LF/CR 外不含 C0/DEL 控制字符。三个 `pdftotext` 原始提取件不据此改写，以保存页边界和无法映射的数学字形；其冻结控制字符计数为：

- `CodexAIGC.manolescu_rozenblyum_2605.08122.txt`：`U+000C=6`；
- `CodexAIGC.rivera_2607.09667v3.txt`：`U+000C=2`；
- `CodexAIGC.rivera_zeinalian_1612.04801.txt`：`U+0002=5, U+0003=215, U+000C=24, U+0010=1, U+0011=1, U+0016=7`。

其中 `U+000C` 是分页符，其余为该旧 PDF 字形抽取产生的原始控制码；研究结论只引用已人工核对的可见文本定位。校验器必须精确匹配这些计数，并拒绝人工撰写文件中的任何控制字符。

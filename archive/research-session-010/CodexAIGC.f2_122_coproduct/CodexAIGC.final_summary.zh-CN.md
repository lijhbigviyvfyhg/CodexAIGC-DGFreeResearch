# 冻结摘要：F₂ profile (1,2,2)

本包完整枚举 (mathbb F_2\langle x,y,z\rangle)、((|x|,|y|,|z|)=(1,2,2)) 上次数 (+1) 的 cochain 微分，并按保持次数的严格 DG-代数同构分类。

- 参数：13 位，共 8192 个候选；完整自同构群 (GL_2(mathbb F_2)\ltimesmathbb F_2^2)，阶 24，包含 (y,z) 各自加 (x^2) 的三角平移。
- (d^2=0)：27 个系数槽；128 个 square-zero 微分。
- 分类：18 个严格 DG-同构类；orbit-size 分布 ({1:3,3:3,4:2,6:4,12:5,24:1})，Burnside 和 (432=24\times18)。
- coproduct：穷尽两个 proper-profile 二分后，7 个类 decomposable、11 个 indecomposable；递归原子多重集歧义为 0。
- cancellation：当总 profile **固定为 (1,2,2)** 且公共因子非空时，没有反例；这不是一般 cancellation 定理。
- 校验：bit-mask 主实现与 literal-word `frozenset` 独立实现逐项一致；后者对全部 8192 个状态和每个 (24^2) 群元素对检查了作用律。

核心数学说明见 `CodexAIGC.f2_122_theorems.zh-CN.md`；全部轨道和稳定映射见 `CodexAIGC.f2_122_orbits.json`；全部 (d^2) 方程见 `CodexAIGC.f2_122_equations.json`；复现命令与文件哈希见 `CodexAIGC.manifest.json`。

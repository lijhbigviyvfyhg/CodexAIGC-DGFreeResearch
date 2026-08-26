# F₂ profile (1,2,2) 的 DG-同构与 coproduct 穷举

## 参数与完整群

- 生成元次数：|x|=1，|y|=|z|=2。
- dx 的基为 xx, y, z；dy、dz 的基均为 xxx, xy, xz, yx, zx。
- 参数位数：13；原始候选：8192。
- d² 有 27 个自由词系数槽，其中 27 个非零、27 个互异非零方程；已对 8192 个候选逐一核对。
- 完整分次自由代数自同构群：GL₂(F₂) ⋉ F₂²，阶 24；两个 F₂ 平移分别把 y、z 加上 x²。

## 精确计数

- 平方零微分：128。
- DG-同构类：18。
- Burnside fixed-point sum：432=24×18。
- orbit-size histogram：{1: 3, 3: 3, 4: 2, 6: 4, 12: 5, 24: 1}。
- rank(d_Q) 原始分层：{0: 116, 1: 12}；轨道分层：{0: 17, 1: 1}。

## Coproduct 与 cancellation

- proper profile 轨道数：(1)=2，(2)=1，(2,2)=1，(1,2)=7。
- block witnesses：9。
- 可分解目标轨道：7；不可分解目标轨道：11。
- 递归原子多重集歧义：0。
- 在总生成元 profile 恰为 (1,2,2)、公共因子非空的穷尽范围内，cancellation 反例数：0。这不声称一般 cancellation 定理。

机器可读的全部轨道、稳定映射与任何显式反例见 CodexAIGC.f2_122_orbits.json；27 个 d² 系数槽见 CodexAIGC.f2_122_equations.json。

## 复现

python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.f2_122_coproduct\CodexAIGC.enumerate_f2_122.py"
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.f2_122_coproduct\CodexAIGC.enumerate_f2_122.py" --check-only
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.f2_122_coproduct\CodexAIGC.verify_f2_122_independent.py"
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.f2_122_coproduct\CodexAIGC.verify_f2_122_independent.py" --check-only

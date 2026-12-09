# Coproduct 研究包：最终摘要

## Proved

- 在 connected cochain unital associative DG k-algebra 范畴中，
  T(V) *_k T(W) ≅ T(V⊕W)，微分是两个因子的 block extension；已逐态射证明 universal property。
- Q(A)=A₊/(A₊)²、generator profile 与线性微分 d_Q 在 coproduct 下取直和。
- 标准全 degree-one 层的生成煤代数取直和，有限对偶非幺结合代数取 componentwise 直积。
- 由有限维 arbitrary algebra 的 Wedderburn–Remak–Krull–Schmidt 定理，标准层的 DG-同构类幺半群是自由交换幺半群；所以任意域上都有唯一不可分解因子多重集与 cancellation。
- 域上 connected augmented DG algebras 的 free product 保持 quasi-isomorphism，并有 H(A *_k B)≅H(A) *_k H(B)。

## Computed

F₂ 上 proper profiles (1)、(2)、(1,1)、(1,2) 分别有 2、1、8、7 个 DG-同构类。对冻结的 (1,1,2) 全集（1096 个微分、80 个轨道），穷举全部两种可能的 profile split：

- 22 个 block-sum 见证落入 18 个可分解轨道；
- 其余 62 个轨道不可分解；
- 递归到原子后的双重因子多重集为 0。

这是列出的五个 profiles 内的精确证书，不是一般 weighted Krull–Schmidt 定理。

## Open

- 一般 weighted DG-isomorphism 幺半群的 cancellation / Krull–Schmidt。
- quasi-isomorphism 类在消去线性 contractible pairs 或选择合适 minimal models 后的 cancellation。
- 下一轮最小反例搜索建议从 F₂ profile (1,1,1,2) 开始，用完整 triangular automorphism orbits，而不是只用同调不变量。

## 关键区分

C=T(v,z)、|v|=1、|z|=2、dv=z、dz=0 在 DG-同构意义下是非平凡且 coproduct-不可分解，但增广 C→k 是 quasi-isomorphism。因此 DG-isomorphism 的 profile/原子计数不能直接传给 quasi-isomorphism。

## 复现

运行：

python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.coproduct_structure\CodexAIGC.enumerate_f2_coproduct_factorizations.py" --check-only

预期核心输出为 1096 / 80 / 18 / 62 / 0。完整定理、逐轨道 JSON 与哈希见同目录的 CodexAIGC.coproduct_theorems.zh-CN.md、CodexAIGC.f2_coproduct_factorizations.json 与 CodexAIGC.manifest.json。

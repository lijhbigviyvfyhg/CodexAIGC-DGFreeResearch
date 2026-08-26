# Replay：weighted linearizable cancellation

## 环境

- Python 3.11+；只使用标准库。
- 工作目录可任意；命令使用绝对路径。
- 运行 `--check-only` 不重写证书，只把重算结果与冻结 JSON 逐字比较。

## 主实现

```powershell
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.weighted_linearizable_cancellation\CodexAIGC.verify_linearizable_primary.py" --check-only
```

预期：

```text
PASS primary {'raw_candidates': 499, 'square_zero_states': 207, 'orbits': 61} {'stabilization_maps': 318, 'source_class_evaluations': 443, 'collisions': 0} e84efb5fffc2eb8f59257649d65741bfbe0857b4153042556d3227f358b29334
```

## 独立实现

```powershell
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.weighted_linearizable_cancellation\CodexAIGC.verify_linearizable_independent.py" --check-only
```

预期同样得到 499 / 207 / 61、318 / 443 / 0 和相同 payload hash。独立实现不
import 主实现；它只读取主证书中公开的 payload hash 进行最终交叉比较。

## 有限窗口边界

- 域固定为 \(\mathbf F_2\)。
- weights 固定为 \(\{4,5,6\}\)。
- 三个 chain groups 的维数各自只取 \(0,1,2\)。
- 只检查总维数仍留在此盒子内、公共因子非零的稳定化映射。
- 计算不是任意域定理的证明，不得由 collision \(=0\) 外推更大窗口。

纸笔定理、定义与量词边界见 `CodexAIGC.linearizable_cancellation_theorems.zh-CN.md`。


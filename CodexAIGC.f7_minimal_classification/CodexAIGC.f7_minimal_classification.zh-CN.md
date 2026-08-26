# F₇ 上权重 (1,1,2) 的 DG free algebra 精确分类

## 结论

- `7^8=5764801` 个二维 based 乘法中，结合（等价地，对偶共结合）的共有 **2833** 个；除 `GL(2,7)` 后有 **8** 个二维结合非幺代数同构类。
- minimal 平方零微分的原始合法参数点有 **9050545** 个；仅除二次平移 `z -> z+h` 后有 **5782321** 个 based 参数点。
- 除完整保持权重的 DG 同构后，minimal stratum 恰有 **3001** 类。
- 合并一般域 rank-one 定理的两个 nonminimal 类，总数为 **3003**。

分类对象精确为

```text
(B, chi_L, chi_R, [tau]) / (Aut(B) x F7^times),
C^n_nu = Hom(B^tensor n, _chi_L F7_chi_R).
```

`B=U*` 是结合非幺代数，不能预设交换；`chi_L,chi_R` 是有序的乘法线性泛函，允许零泛函。`[tau]` 属于实际的非幺 bar `HH^3`。

## 计数口径

- **based 乘法数**：固定有序基 `(x,y)` 上的结合结构张量 `q`，尚未除任何换基。
- **raw minimal 点数**：固定坐标中的全部 `(q,chi_L,chi_R,tau)` 平方零解，尚未除任何坐标变换。
- **平移商点数**：只除 `h in U tensor U` 给出的 `z -> z+h`；仍固定 `U` 的基与 `z` 的尺度。
- **minimal DG 类数**：再除 `GL(U) x F7^times`；逐块等价于上述 `(Aut(B) x F7^times)` 商。
- **raw nonminimal 点数**：完整固定坐标 `(q,ell,tau,L,R)` locus 中两个 rank-one 正规形的互不相交完整群轨道之并。
- **总 DG 类数**：minimal 严格 DG 同构类与两个 nonminimal 类的不交并。

## 八个二维代数块

| 块 | q(x); q(y) | ee, ef, fe, ff | q 轨道 | Aut | chars | raw | 平移商 | DG 类 |
|---|---|---|---:|---:|---:|---:|---:|---:|
| B00 (`q=0`) | 0; 0 | ee=0, ef=0, fe=0, ff=0 | 1 | 2016 | 1 | 5764801 | 5764801 | **2975** |
| B01 (`q=1`) | xx; 0 | ee=e, ef=0, fe=0, ff=0 | 336 | 6 | 2 | 362208 | 3360 | **5** |
| B02 (`q=343`) | yy; 0 | ee=0, ef=0, fe=0, ff=e | 48 | 42 | 1 | 16464 | 336 | **2** |
| B03 (`q=16808`) | xx; xy | ee=e, ef=f, fe=0, ff=0 | 48 | 42 | 2 | 136416 | 192 | **4** |
| B04 (`q=117650`) | xx; yx | ee=e, ef=0, fe=f, ff=0 | 48 | 42 | 2 | 136416 | 192 | **4** |
| B05 (`q=134457`) | xx; xy+yx | ee=e, ef=f, fe=f, ff=0 | 336 | 6 | 2 | 362208 | 3360 | **5** |
| B06 (`q=134800`) | xx+yy; xy+yx | ee=e, ef=f, fe=f, ff=e | 1008 | 2 | 3 | 2222640 | 9072 | **5** |
| B07 (`q=135486`) | xx+3yy; xy+yx | ee=e, ef=f, fe=f, ff=3e | 1008 | 2 | 1 | 49392 | 1008 | **1** |

贡献和：`2975 + 5 + 2 + 4 + 4 + 5 + 5 + 1 = 3001`。

## 精确证书与算法边界

1. **二维乘法穷举。** 独立检查全部 `7^8` 个结构张量的结合律与对偶共结合律，并验证它们恰为八个 `GL(2,7)` 轨道。
2. **block/HH 路径。** 对每个非零二维代数块、ordered character pair，精确计算非幺 bar `Z^3/B^3`，再显式除 `Aut(B) x F7^times`。
3. **Burnside 路径。** 零乘法块有 `HH^3=U^tensor3`；对全部 `GL(2,7) x F7^times` 元直接求八维张量立方表示的固定空间维数。

完整保持权重的 graded automorphism group 阶为 `2016*6*7^4 = 29042496`。

零乘法块 Burnside fixed-point sum 是 **35985600**，除以 **12096** 得 **2975** 类。

没有把九百余万个 minimal 合法点装入 Python 集合后做完整 raw 轨道闭包；本结论依赖已证明的结构商定理、非零块的显式 HH 轨道以及零块的完整 Burnside 和。该边界在 JSON 中逐项记录。

## nonminimal rank-one 层

- `dx=z, dy=0, dz=0`：完整群轨道 115248，稳定子 252。
- `dx=z, dy=yy, dz=0`：完整群轨道 691488，稳定子 42。

两个轨道不交，nonminimal raw 点共有 **806736**；全平方零 locus 的 raw 点共有 **9857281**。

## 可复现性与边界

```powershell
python .\CodexAIGC.classify_f7_112.py --check
python .\CodexAIGC.verify_f7_112.py
python .\CodexAIGC.independent_f7_burnside.py --check
```

- 所有有限域与线性代数计算均为精确整数运算，无随机抽样、浮点恢复或猜测。
- 没有扫描 `7^22`：合法 locus 由 `7^8` 个 based 二维结合乘法、characters 与线性 cocycle 核构造。
- minimal 结构公式与 nonminimal 两正规形的完备性依赖本项目已经冻结的一般域证明；本目录独立计算并核验它们在 F₇ 上的有限轨道后果。
- `elapsed_seconds_informational` 只作性能记录，不进入数学散列比较。


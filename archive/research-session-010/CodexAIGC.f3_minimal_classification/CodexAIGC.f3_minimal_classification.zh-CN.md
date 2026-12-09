# F₃、权重 (1,1,2) 的 minimal DG free algebra 精确分类

## 精确结论

- 二维结合非幺代数的 based 乘法共有 **121** 个，除以 `GL(2,3)` 后共有 **8** 类。
- minimal 平方零微分的原始合法参数点共有 **17865** 个。
- 只除去二次平移 `z -> z+h` 后共有 **7177** 个 based 参数点。
- 除以完整保持权重的 DG 同构后，minimal stratum 恰有 **188** 类。

这里采用

```text
d(u)=q(u),   d(z)=tau+chi_L z-z chi_R,
minimal classes=(B,chi_L,chi_R,[tau])/(Aut(B) x F3^times).
```

`B=U*` 是二维结合非幺代数，不预设交换；characters 允许零映射。这里实际使用非幺 bar cochains `C^n_nu=Hom(B^tensor n,M)`；它逐链同构于外部幺化 `B^+=F3 direct_sum B` 的 normalized Hochschild 复形（`B^+/F3*1 ~= B`），不在此把它含混地改写为未注明约定的 `Ext_{B^e}`。

## 按二维代数块的贡献

| 块 | q(x); q(y) | ee, ef, fe, ff | 交换 | q 轨道 | |Aut(B)| | chars | raw 参数点 | 平移商参数点 | DG 类贡献 |
|---|---|---|---:|---:|---:|---|---:|---:|---:|
| B00 (`q=0`) | 0; 0 | ee=0, ef=0, fe=0, ff=0 | 是 | 1 | 48 | chi_00 | 6561 | 6561 | **162** |
| B01 (`q=1`) | xx; 0 | ee=e, ef=0, fe=0, ff=0 | 是 | 24 | 2 | chi_00,chi_10 | 2160 | 144 | **5** |
| B02 (`q=27`) | yy; 0 | ee=0, ef=0, fe=0, ff=e | 是 | 8 | 6 | chi_00 | 216 | 24 | **2** |
| B03 (`q=244`) | xx; xy | ee=e, ef=f, fe=0, ff=0 | 否 | 8 | 6 | chi_00,chi_10 | 1008 | 32 | **4** |
| B04 (`q=730`) | xx; yx | ee=e, ef=0, fe=f, ff=0 | 否 | 8 | 6 | chi_00,chi_10 | 1008 | 32 | **4** |
| B05 (`q=973`) | xx; xy+yx | ee=e, ef=f, fe=f, ff=0 | 是 | 24 | 2 | chi_00,chi_10 | 2160 | 144 | **5** |
| B06 (`q=1000`) | xx+yy; xy+yx | ee=e, ef=f, fe=f, ff=e | 是 | 24 | 2 | chi_00,chi_11,chi_12 | 4536 | 216 | **5** |
| B07 (`q=1027`) | xx-yy; xy+yx | ee=e, ef=f, fe=f, ff=-e | 是 | 24 | 2 | chi_00 | 216 | 24 | **1** |

贡献和：`162 + 5 + 2 + 4 + 4 + 5 + 5 + 1 = 188`。

## 双重算法核验

第一套算法先取二维代数同构类，再对 ordered character pairs 计算 actual nonunital bar `HH^3`，最后取 `Aut(B) x F3^times` 轨道。第二套算法不使用这个分块计数：它显式列出全部合法 minimal 参数点，并在三个 `GL(2,3)` 生成元、一个 `F3^times` 生成元和四个平移生成元下直接遍历轨道。

- 完整群阶：`|GL(2,3)| * |F3^times| * |U^tensor2| = 48 * 2 * 3^4 = `**7776**。
- 直接遍历合法点：**17865**。
- 直接轨道数：**188**。
- Hochschild 理论代表与直接轨道逐个形成双射：**PASS**。
- 在全部 `3^8=6561` 个 based products 上逐一核验 `q` 共结合等价于 `B` 结合：**PASS**。
- 每块所有 9 个可能线性泛函上逐一核验 character 张量方程等价于乘法性：**PASS**。
- 每块每个 ordered character pair 上核验 `delta_3 delta_2=0`：**PASS**。
- 逐轨道代表显式枚举完整群稳定子；orbit--stabilizer 全部通过，Burnside fixed-pair sum 为 **1461888 = 7776 * 188**。

直接轨道尺寸直方图：`{"1": 1, "8": 5, "16": 4, "24": 35, "48": 117, "72": 5, "144": 1, "216": 8, "432": 3, "648": 6, "1296": 3}`。

这里的 **7177 个平移商参数点** 精确定义为：对每一个 based `q` 和每一个 ordered character pair，把 cocycles `Z^3` 仅按 `tau ~ tau+delta h` 商掉后所得 `HH^3` 类数求和；此时尚未除 `GL(2,3)`、`Aut(B)` 或 `F3^times` 标度。

## 与 nonminimal 两类合并

一般域 rank-one 定理给出恰好两个 nonminimal 正规形。程序另用完整 7776 元群直接计算其轨道：

- `dx=z, dy=0, dz=0`：轨道 **648**，稳定子 **12**；
- `dx=z, dy=y^2, dz=0`：轨道 **1296**，稳定子 **6**。

两轨道不交，所以 nonminimal raw 点共 **1944**；全平方零 locus 的 raw 点共 **19809**。因此 profile `(1,1,2)` 在 F3 上全部 DG 同构类为 **188+2=190**。

## 逐 character pair 数据的位置

完整 JSON 的每个 `algebras[*].ordered_character_pairs[*]` 记录 `dim Z^3`、`dim B^3`、`dim HH^3`、canonical class codes、pair orbit、稳定子与射影 `HH^3` 轨道尺寸。`minimal_classes` 进一步给出每一类的理论代表、直接轨道 canonical 代表、轨道尺寸与稳定子阶。

## 复现与冻结证书

在本目录运行：

```powershell
python .\CodexAIGC.classify_minimal_f3_112.py --check
```

程序会从头重算全部结构层、直接轨道、稳定子、rank-one 轨道和自由词 Leibniz 检查，再逐字节比较冻结 JSON/Markdown/summary，并核对 `CodexAIGC.manifest.json` 中的 SHA-256。

## 证明与计算边界

- 结构定理 `(B,chi_L,chi_R,[tau])/(Aut(B) x k^times)` 取自已冻结的一般域证明；本程序验证其 F₃ 有限后果，不重新替代手工证明。
- 数值完全精确；没有随机抽样，也没有从浮点计算恢复整数。
- 直接轨道遍历只进入已经由结合律、character 方程与线性 cocycle 方程证明合法的参数点，因此没有执行 `3^22` 搜索。
- 主分块枚举分类 minimal stratum；末尾的 nonminimal 数量使用一般域 rank-one 两类定理，并用完整有限群轨道作了直接验证。


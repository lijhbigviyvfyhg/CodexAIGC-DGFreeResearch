# F2、权重 (1,1,2) 的 78 个 minimal DG 类：分层表

本表独立计算并落实已证明的分类：

```text
minimal DG 类 = (B, chi_L, chi_R, [t] in HH^3_nu(B,_chi_L F2_chi_R)) / Aut(B).
```

其中 `B=U*`，`U=<x,y>`；`e,f` 是 `x,y` 的对偶基。character `chi_ab` 表示 `chi(e)=a, chi(f)=b`。所有乘法均为结合但不预设交换或有幺。

## Hochschild、unitization 与逆变换基约定

本表中的 `HH^n_nu(B,M)` 专指非幺复形 `C^n_nu(B,M)=Hom_F2(B^tensor n,M)` 的上同调；character 允许为零。
令外部 unitization `B^+=F2·1 direct_sum B`，并把 `chi` 延拓为 `hat_chi(lambda·1+b)=lambda+chi(b)`，则此复形逐链等同于 `B^+` 的 normalized Hochschild 复形。因此

```text
HH^n_nu(B,M) = HH^n(B^+,M) = Ext^n_{(B^+)^e}(B^+,M).
```

Ext 在有幺 `(B^+)^e`-模范畴中计算；这里没有含混采用非幺 `B^e` 上的 Ext。即使某个 B 本身有单位，零 character 仍给非幺 B-作用，不能省略外部 unitization。

若 DG 换基的 coalgebra 矩阵为 `P`，程序把对应的通常代数自同构记作 `g=(P^{-1})^vee`。固定 B 后的左作用精确为

```text
(chi_L,chi_R,[t]) -> (chi_L o g^{-1}, chi_R o g^{-1}, [t o (g^{-1})^tensor3]).
```

这里 `P^vee(xi)=xi o P`；这一区分同时记录了 coalgebra 对偶的逆变性和 Hochschild cochain 的 pullback 方向。

## 总核验

- based coassociative `q`：28 个。
- `GL(2,2)` 代数同构类：8 个。
- minimal 平方零微分参数点：1000 个。
- minimal DG 同构类：78 个。
- 与冻结代表逐个匹配：78/78。

## 第一层：8 个二维结合代数

| B | 识别 | q(x); q(y) | ee, ef, fe, ff | 交换 | 单位 | \|Aut(B)\| | characters | q 轨道 | raw 参数点 | DG 类贡献 |
|---|---|---|---|---:|---|---:|---|---:|---:|---:|
| B0 (`0x00`) | 二维零乘法代数 | 0; 0 | ee=0, ef=0, fe=0, ff=0 | 是 | 无 | 6 | chi_00 | 1 | 256 | **52** |
| B1 (`0x01`) | F2 与一维零代数的直积（整体无幺） | xx; 0 | ee=e, ef=0, fe=0, ff=0 | 是 | 无 | 1 | chi_00, chi_10 | 6 | 168 | **5** |
| B2 (`0x08`) | 三步零幂代数：f^2=e，其余积为零 | yy; 0 | ee=0, ef=0, fe=0, ff=e | 是 | 无 | 2 | chi_00 | 3 | 24 | **2** |
| B3 (`0x21`) | 左幺、非右幺的三角代数 span(E11,E12) | xx; xy | ee=e, ef=f, fe=0, ff=0 | 否 | 无 | 2 | chi_00, chi_10 | 3 | 96 | **4** |
| B4 (`0x41`) | B3 的反代数；右幺、非左幺 | xx; yx | ee=e, ef=0, fe=f, ff=0 | 否 | 无 | 2 | chi_00, chi_10 | 3 | 96 | **4** |
| B5 (`0x61`) | 对偶数代数 F2[epsilon]/(epsilon^2) | xx; xy+yx | ee=e, ef=f, fe=f, ff=0 | 是 | e | 1 | chi_00, chi_10 | 6 | 168 | **5** |
| B6 (`0x7e`) | 有限域 F4 | xy+yx+yy; xx+xy+yx | ee=f, ef=e+f, fe=e+f, ff=e | 是 | e+f | 2 | chi_00 | 3 | 12 | **1** |
| B7 (`0x81`) | 分裂代数 F2 x F2 | xx; yy | ee=e, ef=0, fe=0, ff=f | 是 | e+f | 2 | chi_00, chi_10, chi_01 | 3 | 180 | **5** |

各块贡献总和：`52 + 5 + 2 + 4 + 4 + 5 + 1 + 5 = 78`。

## 第二层：逐个 ordered character pair 的 HH³_nu 与 Aut 作用

`pair orbit` 是 Aut(B) 对 ordered pair 的轨道；同一 pair orbit 的 DG 贡献只在代表行计数。精确的每个 automorphism 对每个 HH³_nu 类的置换见 JSON 的 `automorphism_action`。

### B0

Aut(B)：g0[e->e, f->f]; g1[e->e+f, f->f]; g2[e->f, f->e]; g3[e->e+f, f->e]; g4[e->f, f->e+f]; g5[e->e, f->e+f]

| (chi_L,chi_R) | dim Z³_nu | dim B³_nu | dim HH³_nu | HH³_nu reps/数量 | pair orbit | pair stabilizer | Aut 对 HH³_nu 类的轨道尺寸直方图 | 该 pair 轨道 DG 贡献 |
|---|---:|---:|---:|---|---|---:|---|---:|
| (chi_00,chi_00) | 8 | 0 | 8 | 256 个；逐项见 JSON 与第三层代表表 | B0.P0 | 6 | size 1: 2, size 2: 1, size 3: 14, size 6: 35 | 52 |

### B1

Aut(B)：g0[e->e, f->f]

| (chi_L,chi_R) | dim Z³_nu | dim B³_nu | dim HH³_nu | HH³_nu reps/数量 | pair orbit | pair stabilizer | Aut 对 HH³_nu 类的轨道尺寸直方图 | 该 pair 轨道 DG 贡献 |
|---|---:|---:|---:|---|---|---:|---|---:|
| (chi_00,chi_00) | 3 | 2 | 1 | 0, yyy | B1.P0 | 1 | size 1: 2 | 2 |
| (chi_00,chi_10) | 3 | 3 | 0 | 0 | B1.P1 | 1 | size 1: 1 | 1 |
| (chi_10,chi_00) | 3 | 3 | 0 | 0 | B1.P2 | 1 | size 1: 1 | 1 |
| (chi_10,chi_10) | 2 | 2 | 0 | 0 | B1.P3 | 1 | size 1: 1 | 1 |

### B2

Aut(B)：g0[e->e, f->f]; g1[e->e, f->e+f]

| (chi_L,chi_R) | dim Z³_nu | dim B³_nu | dim HH³_nu | HH³_nu reps/数量 | pair orbit | pair stabilizer | Aut 对 HH³_nu 类的轨道尺寸直方图 | 该 pair 轨道 DG 贡献 |
|---|---:|---:|---:|---|---|---:|---|---:|
| (chi_00,chi_00) | 3 | 2 | 1 | 0, xyy+yxy | B2.P0 | 2 | size 1: 2 | 2 |

### B3

Aut(B)：g0[e->e, f->f]; g1[e->e+f, f->f]

| (chi_L,chi_R) | dim Z³_nu | dim B³_nu | dim HH³_nu | HH³_nu reps/数量 | pair orbit | pair stabilizer | Aut 对 HH³_nu 类的轨道尺寸直方图 | 该 pair 轨道 DG 贡献 |
|---|---:|---:|---:|---|---|---:|---|---:|
| (chi_00,chi_00) | 2 | 2 | 0 | 0 | B3.P0 | 2 | size 1: 1 | 1 |
| (chi_00,chi_10) | 3 | 3 | 0 | 0 | B3.P1 | 2 | size 1: 1 | 1 |
| (chi_10,chi_00) | 4 | 4 | 0 | 0 | B3.P2 | 2 | size 1: 1 | 1 |
| (chi_10,chi_10) | 2 | 2 | 0 | 0 | B3.P3 | 2 | size 1: 1 | 1 |

### B4

Aut(B)：g0[e->e, f->f]; g1[e->e+f, f->f]

| (chi_L,chi_R) | dim Z³_nu | dim B³_nu | dim HH³_nu | HH³_nu reps/数量 | pair orbit | pair stabilizer | Aut 对 HH³_nu 类的轨道尺寸直方图 | 该 pair 轨道 DG 贡献 |
|---|---:|---:|---:|---|---|---:|---|---:|
| (chi_00,chi_00) | 2 | 2 | 0 | 0 | B4.P0 | 2 | size 1: 1 | 1 |
| (chi_00,chi_10) | 4 | 4 | 0 | 0 | B4.P1 | 2 | size 1: 1 | 1 |
| (chi_10,chi_00) | 3 | 3 | 0 | 0 | B4.P2 | 2 | size 1: 1 | 1 |
| (chi_10,chi_10) | 2 | 2 | 0 | 0 | B4.P3 | 2 | size 1: 1 | 1 |

### B5

Aut(B)：g0[e->e, f->f]

| (chi_L,chi_R) | dim Z³_nu | dim B³_nu | dim HH³_nu | HH³_nu reps/数量 | pair orbit | pair stabilizer | Aut 对 HH³_nu 类的轨道尺寸直方图 | 该 pair 轨道 DG 贡献 |
|---|---:|---:|---:|---|---|---:|---|---:|
| (chi_00,chi_00) | 2 | 2 | 0 | 0 | B5.P0 | 1 | size 1: 1 | 1 |
| (chi_00,chi_10) | 3 | 3 | 0 | 0 | B5.P1 | 1 | size 1: 1 | 1 |
| (chi_10,chi_00) | 3 | 3 | 0 | 0 | B5.P2 | 1 | size 1: 1 | 1 |
| (chi_10,chi_10) | 3 | 2 | 1 | 0, yyy | B5.P3 | 1 | size 1: 2 | 2 |

### B6

Aut(B)：g0[e->e, f->f]; g1[e->f, f->e]

| (chi_L,chi_R) | dim Z³_nu | dim B³_nu | dim HH³_nu | HH³_nu reps/数量 | pair orbit | pair stabilizer | Aut 对 HH³_nu 类的轨道尺寸直方图 | 该 pair 轨道 DG 贡献 |
|---|---:|---:|---:|---|---|---:|---|---:|
| (chi_00,chi_00) | 2 | 2 | 0 | 0 | B6.P0 | 2 | size 1: 1 | 1 |

### B7

Aut(B)：g0[e->e, f->f]; g1[e->f, f->e]

| (chi_L,chi_R) | dim Z³_nu | dim B³_nu | dim HH³_nu | HH³_nu reps/数量 | pair orbit | pair stabilizer | Aut 对 HH³_nu 类的轨道尺寸直方图 | 该 pair 轨道 DG 贡献 |
|---|---:|---:|---:|---|---|---:|---|---:|
| (chi_00,chi_00) | 2 | 2 | 0 | 0 | B7.P0 | 2 | size 1: 1 | 1 |
| (chi_00,chi_10) | 3 | 3 | 0 | 0 | B7.P1 | 1 | size 1: 1 | 1 |
| (chi_00,chi_01) | 3 | 3 | 0 | 0 | B7.P1 | 1 | size 1: 1 | - |
| (chi_10,chi_00) | 3 | 3 | 0 | 0 | B7.P2 | 1 | size 1: 1 | 1 |
| (chi_10,chi_10) | 2 | 2 | 0 | 0 | B7.P3 | 1 | size 1: 1 | 1 |
| (chi_10,chi_01) | 3 | 3 | 0 | 0 | B7.P4 | 1 | size 1: 1 | 1 |
| (chi_01,chi_00) | 3 | 3 | 0 | 0 | B7.P2 | 1 | size 1: 1 | - |
| (chi_01,chi_10) | 3 | 3 | 0 | 0 | B7.P4 | 1 | size 1: 1 | - |
| (chi_01,chi_01) | 2 | 2 | 0 | 0 | B7.P3 | 1 | size 1: 1 | - |

## 第三层：78 个理论类到冻结 DG 代表的对接

以下 `t` 是选定 B 与 pair 坐标中的 HH³_nu 类代表；`dx,dy,dz` 是完整 96 元 graded automorphism 轨道的最小编码代表，因此它的 B/pair 坐标可能已发生基变换。

| ID | B | pair orbit | chosen pair | dim HH³_nu | chosen t | frozen orbit | orbit size | canonical code | (dx;dy;dz) |
|---|---|---|---|---:|---|---:|---:|---|---|
| M00 | B0 | B0.P0 | (chi_00,chi_00) | 8 | 0 | 0 | 1 | `0x000000` | 0; 0; 0 |
| M01 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx | 10 | 3 | `0x000400` | 0; 0; xxx |
| M02 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy | 12 | 6 | `0x000800` | 0; 0; xxy |
| M03 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xyx | 13 | 6 | `0x001000` | 0; 0; xyx |
| M04 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+xyx | 14 | 3 | `0x001800` | 0; 0; xxy+xyx |
| M05 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyx | 16 | 3 | `0x001c00` | 0; 0; xxx+xxy+xyx |
| M06 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xyy | 17 | 6 | `0x002000` | 0; 0; xyy |
| M07 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyy | 18 | 6 | `0x002400` | 0; 0; xxx+xyy |
| M08 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+xyy | 19 | 6 | `0x002800` | 0; 0; xxy+xyy |
| M09 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyy | 20 | 6 | `0x002c00` | 0; 0; xxx+xxy+xyy |
| M10 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+yxx | 21 | 3 | `0x004800` | 0; 0; xxy+yxx |
| M11 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+yxx | 22 | 3 | `0x004c00` | 0; 0; xxx+xxy+yxx |
| M12 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xyx+yxx | 23 | 3 | `0x005000` | 0; 0; xyx+yxx |
| M13 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyx+yxx | 24 | 3 | `0x005400` | 0; 0; xxx+xyx+yxx |
| M14 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+xyx+yxx | 25 | 6 | `0x005800` | 0; 0; xxy+xyx+yxx |
| M15 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xyy+yxx | 26 | 3 | `0x006000` | 0; 0; xyy+yxx |
| M16 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyy+yxx | 27 | 6 | `0x006400` | 0; 0; xxx+xyy+yxx |
| M17 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+xyy+yxx | 28 | 6 | `0x006800` | 0; 0; xxy+xyy+yxx |
| M18 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyy+yxx | 29 | 6 | `0x006c00` | 0; 0; xxx+xxy+xyy+yxx |
| M19 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+yxy | 30 | 6 | `0x008400` | 0; 0; xxx+yxy |
| M20 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+yxy | 31 | 6 | `0x008c00` | 0; 0; xxx+xxy+yxy |
| M21 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xyx+yxy | 32 | 3 | `0x009000` | 0; 0; xyx+yxy |
| M22 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyx+yxy | 33 | 6 | `0x009400` | 0; 0; xxx+xyx+yxy |
| M23 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+xyx+yxy | 34 | 6 | `0x009800` | 0; 0; xxy+xyx+yxy |
| M24 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyx+yxy | 35 | 6 | `0x009c00` | 0; 0; xxx+xxy+xyx+yxy |
| M25 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyy+yxy | 36 | 6 | `0x00a400` | 0; 0; xxx+xyy+yxy |
| M26 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+xyy+yxy | 37 | 6 | `0x00a800` | 0; 0; xxy+xyy+yxy |
| M27 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyy+yxy | 38 | 6 | `0x00ac00` | 0; 0; xxx+xxy+xyy+yxy |
| M28 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+xyx+xyy+yxy | 39 | 6 | `0x00b800` | 0; 0; xxy+xyx+xyy+yxy |
| M29 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyx+xyy+yxy | 40 | 6 | `0x00bc00` | 0; 0; xxx+xxy+xyx+xyy+yxy |
| M30 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+yyx | 41 | 3 | `0x010800` | 0; 0; xxy+yyx |
| M31 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+yyx | 42 | 6 | `0x010c00` | 0; 0; xxx+xxy+yyx |
| M32 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyx+yyx | 43 | 6 | `0x011400` | 0; 0; xxx+xyx+yyx |
| M33 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+xyx+yyx | 44 | 6 | `0x011800` | 0; 0; xxy+xyx+yyx |
| M34 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyx+yyx | 45 | 6 | `0x011c00` | 0; 0; xxx+xxy+xyx+yyx |
| M35 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyy+yyx | 46 | 6 | `0x012400` | 0; 0; xxx+xyy+yyx |
| M36 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyx+xyy+yyx | 47 | 6 | `0x013400` | 0; 0; xxx+xyx+xyy+yyx |
| M37 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyx+xyy+yyx | 48 | 6 | `0x013c00` | 0; 0; xxx+xxy+xyx+xyy+yyx |
| M38 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+yxy+yyx | 49 | 6 | `0x018400` | 0; 0; xxx+yxy+yyx |
| M39 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyy+yxy+yyx | 50 | 3 | `0x01ac00` | 0; 0; xxx+xxy+xyy+yxy+yyx |
| M40 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyx+xyy+yxy+yyx | 51 | 3 | `0x01b400` | 0; 0; xxx+xyx+xyy+yxy+yyx |
| M41 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+xyx+xyy+yxy+yyx | 52 | 6 | `0x01b800` | 0; 0; xxy+xyx+xyy+yxy+yyx |
| M42 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+yxx+yxy+yyx | 53 | 6 | `0x01cc00` | 0; 0; xxx+xxy+yxx+yxy+yyx |
| M43 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyy+yxx+yxy+yyx | 54 | 3 | `0x01e400` | 0; 0; xxx+xyy+yxx+yxy+yyx |
| M44 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxy+xyx+xyy+yxx+yxy+yyx | 55 | 1 | `0x01f800` | 0; 0; xxy+xyx+xyy+yxx+yxy+yyx |
| M45 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyx+xyy+yxx+yxy+yyx | 56 | 3 | `0x01fc00` | 0; 0; xxx+xxy+xyx+xyy+yxx+yxy+yyx |
| M46 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+yyy | 57 | 6 | `0x020c00` | 0; 0; xxx+xxy+yyy |
| M47 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyx+yyy | 58 | 6 | `0x021400` | 0; 0; xxx+xyx+yyy |
| M48 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyy+yyy | 59 | 6 | `0x022400` | 0; 0; xxx+xyy+yyy |
| M49 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyx+yxx+yyy | 60 | 2 | `0x025c00` | 0; 0; xxx+xxy+xyx+yxx+yyy |
| M50 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xxy+xyy+yxx+yyy | 61 | 6 | `0x026c00` | 0; 0; xxx+xxy+xyy+yxx+yyy |
| M51 | B0 | B0.P0 | (chi_00,chi_00) | 8 | xxx+xyx+xyy+yxx+yyy | 62 | 6 | `0x027400` | 0; 0; xxx+xyx+xyy+yxx+yyy |
| M52 | B1 | B1.P0 | (chi_00,chi_00) | 1 | 0 | 1 | 24 | `0x000001` | xx; 0; 0 |
| M53 | B1 | B1.P0 | (chi_00,chi_00) | 1 | yyy | 11 | 24 | `0x000500` | 0; yy; xxx |
| M54 | B1 | B1.P1 | (chi_00,chi_10) | 0 | 0 | 68 | 48 | `0x100001` | xx; 0; zx |
| M55 | B1 | B1.P2 | (chi_10,chi_00) | 0 | 0 | 63 | 48 | `0x040001` | xx; 0; xz |
| M56 | B1 | B1.P3 | (chi_10,chi_10) | 0 | 0 | 73 | 24 | `0x140001` | xx; 0; xz+zx |
| M57 | B2 | B2.P0 | (chi_00,chi_00) | 1 | 0 | 2 | 12 | `0x000008` | yy; 0; 0 |
| M58 | B2 | B2.P0 | (chi_00,chi_00) | 1 | xyy+yxy | 15 | 12 | `0x001820` | 0; xx; xxy+xyx |
| M59 | B3 | B3.P0 | (chi_00,chi_00) | 0 | 0 | 4 | 12 | `0x000041` | xx; xy; 0 |
| M60 | B3 | B3.P1 | (chi_00,chi_10) | 0 | 0 | 69 | 24 | `0x100041` | xx; xy; zx |
| M61 | B3 | B3.P2 | (chi_10,chi_00) | 0 | 0 | 64 | 48 | `0x040041` | xx; xy; xz |
| M62 | B3 | B3.P3 | (chi_10,chi_10) | 0 | 0 | 74 | 12 | `0x140041` | xx; xy; xz+zx |
| M63 | B4 | B4.P0 | (chi_00,chi_00) | 0 | 0 | 5 | 12 | `0x000081` | xx; yx; 0 |
| M64 | B4 | B4.P1 | (chi_00,chi_10) | 0 | 0 | 70 | 48 | `0x100081` | xx; yx; zx |
| M65 | B4 | B4.P2 | (chi_10,chi_00) | 0 | 0 | 65 | 24 | `0x040081` | xx; yx; xz |
| M66 | B4 | B4.P3 | (chi_10,chi_10) | 0 | 0 | 75 | 12 | `0x140081` | xx; yx; xz+zx |
| M67 | B5 | B5.P0 | (chi_00,chi_00) | 0 | 0 | 6 | 24 | `0x0000c1` | xx; xy+yx; 0 |
| M68 | B5 | B5.P1 | (chi_00,chi_10) | 0 | 0 | 71 | 48 | `0x1000c1` | xx; xy+yx; zx |
| M69 | B5 | B5.P2 | (chi_10,chi_00) | 0 | 0 | 66 | 48 | `0x0400c1` | xx; xy+yx; xz |
| M70 | B5 | B5.P3 | (chi_10,chi_10) | 1 | 0 | 76 | 24 | `0x1400c1` | xx; xy+yx; xz+zx |
| M71 | B5 | B5.P3 | (chi_10,chi_10) | 1 | yyy | 78 | 24 | `0x1600c1` | xx; xy+yx; yyy+xz+zx |
| M72 | B6 | B6.P0 | (chi_00,chi_00) | 0 | 0 | 7 | 12 | `0x0000ee` | xy+yx+yy; xx+xy+yx; 0 |
| M73 | B7 | B7.P0 | (chi_00,chi_00) | 0 | 0 | 8 | 12 | `0x000101` | xx; yy; 0 |
| M74 | B7 | B7.P1 | (chi_00,chi_10) | 0 | 0 | 72 | 48 | `0x100101` | xx; yy; zx |
| M75 | B7 | B7.P2 | (chi_10,chi_00) | 0 | 0 | 67 | 48 | `0x040101` | xx; yy; xz |
| M76 | B7 | B7.P3 | (chi_10,chi_10) | 0 | 0 | 77 | 24 | `0x140101` | xx; yy; xz+zx |
| M77 | B7 | B7.P4 | (chi_10,chi_01) | 0 | 0 | 79 | 48 | `0x180101` | xx; yy; yz+zx |

## 证明/计算边界

- 理论识别 `(B,chi_L,chi_R,[t])` 来自 minimal 分类定理；本程序没有重新证明该定理。
- 本程序对有限部分做穷举：coassociativity、characters、Hochschild `delta2/delta3`、`Aut(B)` 作用、96 元 DG 轨道，以及与冻结代表的全双射。
- 程序内部的 Hochschild/基变换轨道，已对 78 个类逐项与独立枚举器的直接代换共轭轨道比较；每一个轨道集合（不只是计数）都完全相同。
- `HH^3_nu` 使用上文固定的非幺 Hochschild/unitization 约定。
- Aut(B) 的 JSON 同时给出 coalgebra 矩阵 `P` 与 B 上的 `g=(P^{-1})^vee`；类作用为 `[t] -> [t o (g^{-1})^tensor3]`，避免把 dual/change-of-basis 与 cochain pullback 的方向混淆。
- 8 个代数只按计算规范编号 B0--B7；没有把它们强行对应到文献中依赖域或有幺约定的命名表。

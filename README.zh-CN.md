# 正下密度素数集上的保同余数列

Guoyu Wen · [English](README.md) · [英文论文](paper/Guoyu-Wen.pdf) · [复现步骤](VERIFY.md)

对固定素数集 $P$，令

$$
\beta=\liminf_{x\to\infty}\frac{1}{x}\sum_{p\in P,\,p\le x}\log p>0.
$$

若整数数列对每个 $p\in P$、每个 $n\ge0$ 都满足 $a_{n+p}\equiv a_n\pmod p$，且 $\limsup|a_n|^{1/n}<e^\beta$，则存在同一个有理系数多项式在所有非负整数点给出这些值。这里允许加权密度振荡。密度收敛时，结论涵盖 Kuperberg 期刊版猜想 1.7。

## 从哪里开始

- [完整数学命题](verification/Statement.lean) 展开了素数筛选、求和与初始差分。
- [主定理入口](Kuperberg/Main.lean) 的 `DirectionSeven.real_cutoff` 同时给出统一截断和多项式性。命名空间沿用研究期间的内部编号。
- [复核脚本](verification/check.py) 逐项重编、核对公理，并用同一 Lean 内核在 Mathlib 环境上重放。论文第 9 节的例子及临界构造另作纸笔论证。

安装 elan、Git、Python 3.10 或更新版本后，在仓库根目录运行：

```sh
lake exe cache get
lake build
lake env python3 verification/check.py
```

Windows 上若解释器名为 python，把最后一行改成 `lake env python verification/check.py`。保留仓库锁定的工具链与依赖版本。

[方法与代码归属](REFERENCES.md) · [AI 使用声明](AI-USE.md) · [代码许可](LICENSE)

请区分 Lean 所核查的形式化命题、论文各段的自然语言论证和方法优先权。欢迎报告具体的数学疑点或复现问题。

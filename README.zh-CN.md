<p align="center"><img src="assets/cover.svg" width="100%" alt="SAQG 共享面积量子引力"></p>

[English](README.md) · [阅读核心论文](papers/overview/manuscript.pdf) · [下载第六版论文](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/releases/tag/v2026.12.21.6.1) · [技术审阅](docs/REVIEW.md)

# 共享面积量子引力

**第六版 · 2026 年 12 月 20 日 · 两篇修订稿和一篇沿用的专题论文，共 174 页**

**12 月 22 日更新** · [第 17 节勘误](docs/ERRATUM-17.md) · [Lean 4.37.1 工程](formal/v6/) · [六个联合定理的完整陈述和公理依赖](formal/v6/checks/JointSix.txt)

长稿第 67 页补上中间逆式遗漏的因子，式（17.3）及响应排序不变。工程列出 7,692 个具名声明的公理依赖，包含上游引理。六个联合定理在给定制备、校准和几何估计的条件下，将剪切响应、零动量斜率和几何作用量的弱极限联系起来。

两个端点共享一块面积时，它们的量子运动能否决定引力的强度？SAQG 从端点相遇时的形变出发，研究共享带如何携带能量，以及同一组微观参数如何决定材料对剪切的响应和光束的聚焦。

| 论文 | 主要内容 | PDF | 源码 |
|---|---|---|---|
| [共享面积量子引力](papers/overview/) | 从接触区的量子演化到四维引力场 | [16 页](papers/overview/manuscript.pdf) | [TeX](papers/overview/main.tex) |
| [共享面积的动力学](papers/theory/) | 量子物质、四维引力与非线性响应的适用范围 | [124 页](papers/theory/manuscript.pdf) | [TeX](papers/theory/main.tex) |
| [辐射能带走什么](papers/return/) | 能量、反冲与量子信息恢复，沿用第五版 | [34 页](papers/return/manuscript.pdf) | [TeX](papers/return/main.tex) |

**[Lean 统一索引 · 7,692 个声明](formal/v6/checks/Verified.tsv)** · [工程与证明导读](formal/v6/)

[第 2–36 节逐节索引](formal/v6/checks/SECTIONS.md)收录了全部 35 节的形式化成果，工程共 2,896 份 Lean 源码。[第 9 节](formal/v6/checks/SECTION-09.md)已收录有条件的有限光滑提升和径向法向量检验。仍需证明同一条物理参考历史满足提升所需的条件。本次沿用已有核验记录，未对合并后的工程重新编译。

## 阅读路径

从[短稿第 2 页](papers/overview/manuscript.pdf#page=2)的接触哈密顿量出发，可以看到有限耦合下端点形状的精确演化。[长稿第二部分](papers/theory/manuscript.pdf#page=26)给出从面积法向荷到四维曲率项的推导，并列出共同标架、相容边长与独立度规变分等条件。

[短稿第 6 节](papers/overview/manuscript.pdf#page=10)展示了一项能区分三种微观作用的检验。即使静态引力强度相同，首次产生粒子对时的吸收也可能不同。对有限周长的共享带，还需分别核对[轴向应力和传播响应](papers/theory/manuscript.pdf#page=84)。

[长稿第五部分](papers/theory/manuscript.pdf#page=113)解释了所检验的非线性延拓为何失败。即使真实粒子产生受到抑制，弹性引力子散射振幅仍会增长。线性响应结果保留，文中在明确的色散与红外条件下给出了有限能区的角动量约束。完整紫外理论与一般黑洞蒸发仍待研究。

人类确定研究目标，AI 参与构造、推导和写作。欢迎独立审阅。[构建与校验](docs/BUILD.md) · [Lean 源码与复编](formal/README.md) · [版本与来源](docs/PROVENANCE.md)

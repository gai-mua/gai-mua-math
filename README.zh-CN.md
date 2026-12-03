# GAI-MUA Math 1.0（Topos-MoE）

<p align="center"><img src="assets/banner.png" alt="GAI-MUA Math 1.0（Topos-MoE）"></p>

<p align="center">
<a href="https://doi.org/10.5281/zenodo.24745089"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.24745089.svg" alt="DOI"></a>
<a href="https://hexagonmath.org/2612.00326"><img src="https://img.shields.io/badge/Hexagon-2612.00326-1f6feb" alt="Hexagon 2612.00326"></a>
<a href="https://doi.org/10.5281/zenodo.24745109"><img src="https://img.shields.io/badge/%E8%A7%84%E6%A0%BC-1.0.0-6b4fbb" alt="规格"></a>
<a href="https://doi.org/10.5281/zenodo.24745118"><img src="https://img.shields.io/badge/%E8%AE%BA%E6%96%87-1.0.0-0b7285" alt="论文"></a>
<a href="https://orcid.org/0009-0000-8718-222X"><img src="https://img.shields.io/badge/ORCID-0009--0000--8718--222X-A6CE39?style=flat" alt="ORCID 0009-0000-8718-222X"></a>
<a href="LICENSE"><img src="https://img.shields.io/badge/%E8%AE%B8%E5%8F%AF-Apache--2.0-blue" alt="Apache-2.0"></a>
<img src="https://img.shields.io/badge/Lean-4.36.0--rc2-6b4fbb" alt="Lean 4">
<img src="https://img.shields.io/badge/python-3.12%20%7C%203.13-3776ab" alt="Python">
<a href="https://github.com/gai-mua/gai-mua-math/actions/workflows/ci.yml"><img src="https://github.com/gai-mua/gai-mua-math/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
<a href="https://github.com/gai-mua/gai-mua-math/releases/tag/v1.0.0"><img src="https://img.shields.io/badge/%E5%8F%91%E5%B8%83-v1.0.0-brightgreen" alt="发布"></a>
<a href="https://grothendiecklab.com/gai-mua/"><img src="https://img.shields.io/badge/%E7%BD%91%E7%AB%99-%E6%BC%94%E7%A4%BA-informational" alt="网站"></a>
<a href="README.md"><img src="https://img.shields.io/badge/lang-English-blue" alt="English"></a>
</p>

<p align="center"><b>以验证为先的递归数学发现引擎。</b><br>
每一个结果都由 Lean 4 内核判定。引擎可以提议、搜索与组装——但它从不要求被信任。</p>

GAI-MUA Math 1.0 是格罗滕迪克机器的工程化实现；这台机器是格罗滕迪克纲领的核心。它把数学结构发现变成一个可检查的工作流：带类型的数学世界、拓扑斯原生内核、由内核把关的推理模型，以及第三方可以重放的每一步记录。

<p align="center"><img src="assets/readme/fig-architecture.png" width="86%" alt="GAI-MUA 的体系结构"></p>

## 架构

引擎由四层构成，每一层都是为了让下一层可被检查。

- **数学基底**：在 L0 层给出范畴、代数与 site 的有限表示，以及同调代数、下降与上同调在这些有限对象上的运算。
- **拓扑斯原生内核**：九层塔，L0 到 L8——语境 site、带注意力作为限制映射传输的胞腔层、核激活与下降求解器、障碍头、内部逻辑头，以及和乐与基变换。内核不认识数学世界；是世界系统把它的运算作用到数学内容上。
- **世界系统与发现循环**：带类型的数学世界（GMUS）、已证方法的演算与它生成的语言（GMLS），以及升海循环——把一个已认证的障碍变成猜想、证明、方法、语言与新的世界。
- **元层 M1–M3**：反思从记录中读出引擎自身的失败，返回带修复假设的类型化元障碍；潜变量排序为引擎可尝试的策略排序；生成的代码被限制在原子语言内，越界即在加载前被拒绝。

Lean 4 是引擎产出的定理被形式化验证所用的语言。内核判定，模型提议，记录让两者都可重放。

## 为什么是 GAI-MUA

- **未经内核检查的内容一律不被信任。** 证明、准入、晋升与世界变更都经过同一个 Lean 4 内核；推理模型是提议者，不是权威。
- **发现是一条工作流，而不是一次提示。** 障碍变成猜想，猜想变成证明，证明变成可复用的方法乃至新的数学世界——每一步都被记录、签名、可重放。
- **推理过程可审查。** 每个目标都标明是哪一位专家闭合的；每次运行都带有记录与判定；发布中的每一个数字都可以从仓库复现。

## 一个证明如何产生

<p align="center"><img src="assets/readme/fig-pipeline.png" width="86%" alt="从命题到经过检查的证明"></p>

命题进入引擎，经 **Topos-MoE** 路由，最终给出内核接受的证明——或在停止处给出精确的障碍。内建的判定过程先尝试；整段证明模型写出并修复证明；逐步模型只在能力区域覆盖的前提下补齐剩余目标；各片段被粘合，组装后的证明交内核检查。返回结果包含证明、每个目标背后的专家，以及内核对该次运行的判定。

## 能力

| | |
|---|---|
| **经过检查的证明** | `gaimua prove` 返回内核接受的证明、每个目标的负责专家与本次运行的记录——或搜索停止处的障碍 |
| **Topos-MoE 路由** | 专家是能力区域的开子拓扑斯；只有当各区域覆盖全部目标时，一个家族才被准入；覆盖是检查出来的，不是打分出来的 |
| **带类型的数学世界** | 命题、假设、资源与允许的操作都是带类型的对象；缺失的构造是一条带类型的记录，而不是猜测 |
| **递归发现** | 升海循环把障碍变成猜想、证明、方法、语言与新的数学世界，每一项都由内核准入 |
| **可重放的记录** | 内容寻址的记录、以 SHA-256 固定的输入、冻结的发布版本，以及可复现每一个数字的命令 |
| **与模型无关的接入** | 带类型的 JSON-RPC 内核服务与 MCP 服务器：任何语言模型都可以拿想法去内核检验，而不持有任何权限 |

## 最低配置要求

- Python 3.12 或 3.13、`uv`，以及通过 `elan` 安装的 Lean 4；Linux、macOS 或 Windows。
- 8 GB 内存与 12 GB 可用磁盘，用于 Lean 内核与 Mathlib（二者只需构建一次）。
- 推理模型（可选）：NVIDIA GPU，8 GB 显存（24 GB 可让两个模型同时常驻）、16 GB 模型文件磁盘空间，以及 llama.cpp。没有 GPU 时，引擎以纯 CPU 运行，每个证明仍会被检查。

## 安装

```sh
# Lean 内核（一次）：Lean v4.36.0-rc2 与固定版本的 Mathlib
cd lean && lake exe cache get && lake build gaimua-kernel
# Python 软件包
cd .. && uv sync --frozen
uv run gaimua doctor              # 本机可运行什么，以及为它选择的执行模式
uv run gaimua models pull         # 可选：推理模型（16 GB），逐个校验 SHA-256
```

`gaimua doctor` 会检查本机并自动选择执行模式：纯 CPU、8 GB 显存（两个推理模型先后运行）或 24 GB 显存（两者同时常驻）。它会逐项报告检查结果，并给出失败时的补救办法。模型存放于 `GAIMUA_MODELS`（默认 `~/.cache/gaimua/models`）；llama.cpp 的 `llama-server` 通过 `GAIMUA_LLAMA_SERVER` 或 `PATH` 查找。

## 快速开始

```sh
uv run gaimua prove "∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1)" --open Finset
```

命令会输出内核接受的证明、每个目标背后的专家，以及本次运行的记录。命题经 Topos-MoE 路由（规格第 35 章；`src/gaimua/discover/moe.py`）；专家及其能力区域声明在 `src/gaimua/discover/experts.json` 中，并由内核准入。

## 在语言模型中调用（MCP）

`gaimua mcp-serve --prove` 通过标准输入输出，把内核与引擎提供给任何 MCP 客户端：`lean_check`、`lean_step`、`lean_resolve`、`lean_premises` 与 `prove`。服务端对引擎的记录与签名权限是只读的：模型可以拿任何想法去内核检验，但不能准入、签名或晋升结果。Claude Desktop、Cursor 与通用客户端的配置见 `examples/`。

## 仓库内容

| 路径 | 内容 |
|---|---|
| `src/` | Python 软件包：调度、专家、记录、签名、评测 |
| `tests/` | 测试套件，标注它所检查的要求编号 |
| `lean/` | Lean 4 开发：可信内核、库、审计与向量 |
| `tools/` | `sw_check.sh`、公理门禁、追溯矩阵 |
| `reproduce/` | 三个驱动：记录运行、消融、结果记录 |
| `docs/paper/` | 论文补充材料：每个锚点及其公理闭包、运行证明 |
| `campaigns/` | 冻结的战役任务集 |
| `research/` | 发现库的研究笔记 |
| `data/` | 门禁与驱动读取的冻结输入 |
| `vectors/` | Lean 与 Python 共享的规范向量与记录向量 |
| `archive/` | 结果驱动用于对照的存档记录 |

## 复现

论文中的每一个数字都由本仓库中的命令产生，所有输入都已固定。

```sh
bash tools/sw_check.sh                    # 测试、Lean 构建 + 公理审计、共享向量、追溯
uv run --frozen python -B reproduce/recorded_run.py   # 论文中的运行（需要模型）
uv run --frozen python -B reproduce/ablation.py       # 消融的四种配置
uv run --frozen python -B reproduce/results.py        # 写出 out/software/RESULTS-v1.0.0.json
```

记录写入 `out/software/`；论文附录 A 印出的就是这些命令。

## 1.0.0 版的范围

- 引擎返回的每个证明都已由 Lean 4 内核检查；模型只是提议者。
- 引擎不训练模型。推理模型按其各自的许可使用，不再分发。
- 1.0.0 不提供托管 API 服务、Docker 镜像或 PyPI 发布；这些列入 1.0.x。
- 规格是契约；若规格与代码不一致，以规格为问责单位。

## 作者与 AI 使用

WiseMotif.ai 是一家 AI 原生公司，本文所述工作全程在 AI 辅助下完成，包括 GAI-MUA 引擎本身。引擎的架构、思想与理论出自作者，作者对工作负责。作品受版权保护。

## 文档

| | |
|---|---|
| **论文** | *GAI-MUA Math: A Topos-Native Engine for Recursive Mathematical Discovery*——doi:[10.5281/zenodo.24745118](https://doi.org/10.5281/zenodo.24745118) |
| **规格** | 《GAI-MUA：工程规格》1.0.0 版——doi:[10.5281/zenodo.24745109](https://doi.org/10.5281/zenodo.24745109) |
| **网站** | [grothendiecklab.com/gai-mua](https://grothendiecklab.com/gai-mua/) |
| **复现** | 发布中的每一个数字：`bash tools/sw_check.sh` 与 `reproduce/` 下的驱动脚本（论文附录 A） |

## 引用

```bibtex
@misc{liu2026gaimuamath,
  title  = {GAI-MUA Math 1.0 (Topos-MoE): the engine},
  author = {Liu, Vincent},
  year   = {2026},
  doi    = {10.5281/zenodo.24745089},
  note   = {Version 1.0.0}
}
```

## 许可

Apache License 2.0（`LICENSE`）。推理模型按其各自的许可使用（`NOTICE`）。

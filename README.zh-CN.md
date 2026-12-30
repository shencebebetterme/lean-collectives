# Lean Collectives 通信记录验证

用 Lean 4 逐进程核对 PyTorch 分布式通信的输入、结果和等待顺序。

[English](README.md) · [等待顺序证明](#格式与证明范围) · [记录格式 v1](#记录格式-v1) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

> **把一次等待提前，三个 Gloo 通信组就陷入循环等待。超时重试后，六次通信的结果却与原来完全一致。**

PyTorch Distributed 作业卡住时，先对照各个进程的提交和等待顺序。
[等待顺序检查器](scripts/overlap.py)能指出哪个组还缺哪次提交，以及负责提交的进程卡在了哪里。

## 找到被阻塞的调用

在仓库根目录运行以下命令。用 Elan 安装 Lean 4.35.0，准备 Python 3.10 或更新版本。
离线复验已有 CPU 记录只需 Lean 和 Python 标准库。

```sh
lake build
python3 -S scripts/overlap.py examples/overlap.json

# 反例，预期退出码 1
python3 -S scripts/overlap.py examples/overlap-cycle.json
```

| 进程 0 的操作顺序 | 退出码 | `order` 中的调用数 | `drain` 中的调用数 |
|---|---|---:|---:|
| [提交两次归约后才等待](examples/overlap.json) | 0 | 6 | 6 |
| [第一次提交后就等待](examples/overlap-cycle.json) | 1 · `wait_cycle` | 3 | 6 |

`order` 要求进程等到调用成功才继续。按这个条件，故障记录中只有三次聚集可以完成。
允许按实测记录在 150 毫秒后超时返回并重试时，`drain` 找到了完成全部六次调用的顺序。

先看 `blocked` 中的 `[[2,1],0,[0,1]]`。进程 0 正在等待 0 号组，无法提交 2 号组的归约。
把这次提交移到等待之前，就能解除本例的[循环等待](#重叠通信组与阻塞等待)。
[Lean 证明](Overlap.lean)判定两种等待策略下的执行顺序是否可行，后端耗时取自实测。

[复验命令与证明](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-collectives)

## 运行

检查单个已完成的通信组时，Lean 命令行工具逐进程核对操作顺序、数据类型、数量和元素去向，
覆盖[六种操作](#记录格式-v1)和不均匀的 AllToAll 分片。无需外部 Lean 依赖。

```sh
lake build
.lake/build/bin/collectives examples/gloo.json
.lake/build/bin/collectives examples/bad-split.json  # 预期退出码 1
```

普通模式输出 JSON。退出码 0 表示通过，1 表示拒绝，2 表示参数、输入输出、格式或规模错误。
拒绝时报告首处失败的检查、从零开始的轮次和组内位置，涉及对端时一并给出其位置。
组级错误沿用第 0 轮第 0 位。

```json
{"peer":1,"reason":"send/recv count","round":0,"slot":0,"valid":false}
```

## 收发总量相同，分片仍会错位

[错误分片样例](examples/bad-split.json)中，各进程的收发总量都对，展平后的数据也符合预期。
但进程 0 向进程 1 发送了两个元素，进程 1 只把其中一个元素记到了进程 0 名下。
检查器会指出发生矛盾的有向通信边。

## 记录格式 v1

每个文件记录一个非空有序通信组，全局进程编号互异，`ranks` 与 `group` 顺序一致。
每个进程提供相同且非零的事件数，事件下标对应轮次。同一轮操作及类型必须一致。
缓冲区是有符号 int32 或 int64 一维列表，计数单位统一为展平后的**标量元素**。

```json
{"version":1,"group":[3,8],"ranks":[
  {"rank":3,"events":[{"op":"all_to_all","dtype":"int64","input":[10,11,12],"output":[10,20],"send":[1,2],"recv":[1,1]}]},
  {"rank":8,"events":[{"op":"all_to_all","dtype":"int64","input":[20],"output":[11,12],"send":[1,0],"recv":[2,0]}]}
]}
```

| op | 检查语义 |
|---|---|
| all_reduce | 对等长输入逐元素求和，各进程得到完整结果。 |
| all_gather | 按组内顺序拼接等长输入，各进程得到完整结果。 |
| reduce_scatter | 对等长输入逐元素求和，按组内顺序分发等长连续片段。 |
| broadcast | 各进程指定相同的全局 `root` 编号，输入等长，输出均为根进程输入。 |
| all_to_all | `send`、`recv` 各按组内顺序列出每个对端的元素数，允许不均匀和零长度，逐边检查数量与内容。 |
| send_recv | 沿用上述分片格式，每个进程向一个其他进程发送、从一个其他进程接收，均为正长度，模拟一次已完成的无标签批量收发。 |

只有广播提供根编号。无需分片的操作省略分片字段或填空列表。输入采用最多 20 位的十进制整数，
禁止转义、重复键及未知字段。文件上限 2 MiB，最多 64 个进程，每进程 256 个事件，
每缓冲区 4096 个元素。证书针对可信小样例，最多 8 个进程、每进程 16 个事件、
每缓冲区 64 个元素。普通检查器支持更大的记录。操作语义允许时，缓冲区可以是空列表。
整份记录必须有参与进程和实际轮次。

## 对照原始记录复验证书

先执行 `lake build`。复验时只需 Python 3.10+ 标准库和 Lean。

```sh
.lake/build/bin/collectives --emit-lean examples/gloo.json > /tmp/CollectivesReplay.lean
python3 scripts/verify.py examples/gloo.json /tmp/CollectivesReplay.lean
.lake/build/bin/collectives --emit-lean examples/bad-split.json > /tmp/BadSplit.lean
python3 scripts/verify.py examples/bad-split.json /tmp/BadSplit.lean  # 预期退出码 1
```

生成证书成功均返回 0。[复验脚本](scripts/verify.py)返回 0 代表内核确认接受，
1 代表内核确认拒绝。两者均在原有 JSON 中增加 `"verified":true`。参数、输入、大小、
证书错配或复验错误返回 2。只在原始文件尾部多加一个换行，仍能解析的输入也会触发
标准错误 `certificate mismatch`。修改检查器或输入后请重新生成证书。

复验脚本只读取一次记录，从同一快照重新生成证书并比对**全部字节**。
证书用一行加引号的注释保留原始 JSON，含全部载荷。脚本不会运行传入的 Lean 文件，
只在私有临时目录编译新生成的证明。Python 另行解析同一 JSON 并独立构造类型化字面量，
Lean 用 `rfl` 检查二者完全相等。直接运行外来的 Lean 文件可能执行任意代码，
也无法证明它与目标记录对应。

### 证明覆盖范围

* [形式化模型](Collectives.lean)用 `no_failure_iff` 证明查询首处失败的 CLI 判定
  与 `accept` 等价。编译时对求和使用数组索引，依据是已证明的 `@[csimp]` 等式。
* 正例证书的 `Replay.semantics : Verified capture` 通过 `accepted_semantics`
  从内核算出的接受结论直接推出，不额外假定操作或预期结果。通信组和轮次非空，
  每个位置均有真实事件。`SlotSpec` 按实际操作给出类型、数值范围、操作一致性和输出语义。
  每个求和位置都能从每个源进程取到实际数据。聚集按组内顺序拼接，广播根是组内实际存在且
  各进程一致指定的全局编号。
* 分片操作保证分片完整、有向边计数一致、按源进程顺序重建整个接收缓冲区，
  批量收发的每个方向各有一个非自身对端。`accepted_transfer` 证明两端前缀和
  偏移处的值相同，`reassemble` 处理零长度分片。`Replay.routing` 专用于分片轮次。
* 内核以 `decide +kernel` 复算两种结论，拒绝证书还证明首处失败的检查、原因和位置。
  这保证接受结果满足模型语义，拒绝时精确定位检查项，未证明覆盖后端的一切合法行为。

## 本地验证与 PyTorch 差分测试

```sh
scripts/check.sh
python3.13 -m venv .venv
.venv/bin/python -m pip install -r requirements-gloo.txt
PYTHON=.venv/bin/python scripts/check.sh --gloo
```

离线测试审计公理、运行 leanchecker，逐个篡改 142 个实测输出元素、分别删除 279 个字段，
检查数值与规模边界，覆盖证书替换、附加代码、字节变化、只有 AllReduce 的正例和空分片。

Linux CPU 测试通过[真实 PyTorch Gloo](scripts/gloo.py)在回环接口上通信，
通过文件会合。它逐字节复现[三进程记录](examples/gloo.json)与[全局编号 0、2、3
的子组记录](examples/subgroup.json)，并复验两份实测记录的新证书。子组共 12 轮，
覆盖 int64 与 int32。第一次广播的根为全局进程 2，对应组内位置 1。
另用 2、3、4 个进程各运行 72 轮，将实际输出与 Lean 比对，变换宽度、分片和广播根。

将 [MoE 联合案例](https://github.com/shencebebetterme/lean-moe-routing)的仓库放到相邻目录后，可检查同一格式的两份记录。

```sh
.lake/build/bin/collectives ../lean-moe-routing/examples/ep-transport.json
.lake/build/bin/collectives ../lean-moe-routing/examples/ep-transport-bad.json
```

两份记录均忠实传送所给缓冲区。第二份在收发两端同步交换了两个作业的编号，
[MoE 检查器](https://github.com/shencebebetterme/lean-moe-routing)结合预期分发计划能拒绝这份记录。

## 重叠通信组与阻塞等待

三个 Gloo 进程依次创建 0、1、2 号通信组，成员分别为 `[0,1]`、`[1,2]` 和 `[0,2]`。
各组先同步执行 int32 AllGather，再异步执行 int64 AllReduce。
[基准记录](examples/overlap.json)中，进程 0 提交两次归约后才开始等待。
[另一份实测记录](examples/overlap-alt.json)中，三个进程都采用这种顺序，聚集顺序和缓冲区宽度也有变化。

在[故障记录](examples/overlap-cycle.json)中，进程 0 将一次等待提前了一条指令。
三次聚集完成后，每次归约都还缺一个成员提交。

| 待完成的组 | 尚未提交的进程 | 该进程正在等待的组 |
|---|---|---|
| 0 | 1 | 1 |
| 1 | 2 | 2 |
| 2 | 0 | 0 |

沿箭头看每个组还缺谁提交，以及这个进程正在等哪个组。

```mermaid
flowchart TD
    A["组 0"] -->|进程 1 等待| B["组 1"]
    B -->|进程 2 等待| C["组 2"]
    C -->|进程 0 等待| A
```

在 CPU Gloo 上，进程 0 调用的 `Work.wait` 达到 150 毫秒上限，抛出
`Operation timed out!`，此时句柄仍未完成。采集程序随即提交 2 号组的归约，
再对原句柄重试并完成所有操作。**三个组的全部观测值**与第一组实测完全相同，
包括所有输入和输出。若要求首次等待必须成功才能继续，循环就无法解除。
拒绝证书分别证明了这两种顺序的结果。

### 离线复验三份记录

执行 `lake build` 后，只需 Python 标准库和 Lean。

```sh
out=$(mktemp -d)
python3 -S scripts/overlap.py examples/overlap.json --write "$out/Good.lean"
python3 -S scripts/overlap.py examples/overlap.json --verify "$out/Good.lean"
python3 -S scripts/overlap.py examples/overlap-alt.json --write "$out/Alt.lean"
python3 -S scripts/overlap.py examples/overlap-alt.json --verify "$out/Alt.lean"
python3 -S scripts/overlap.py examples/overlap-cycle.json --write "$out/Cycle.lean" || test "$?" -eq 1
python3 -S scripts/overlap.py examples/overlap-cycle.json --verify "$out/Cycle.lean" || test "$?" -eq 1
```

直接检查、`--write` 和 `--verify` 三种模式都用 `--trust=0` 复验新生成的 Lean 证明。
三种模式都输出 JSON，退出码 0 代表接受，1 代表内核确认拒绝，2 代表格式、
规模、参数、读写、证明复验或输入绑定错误。`--write` 要求文件尚不存在。
`--verify` 先比对重新生成的证书字节，绝不执行传入的证明。
改动证书，或只在输入末尾增加一个换行，都会触发 `certificate mismatch`。
证书包含原始输入的 SHA-256 摘要和所有类型化的组与进程记录。

`order` 计算所有等待都必须成功时的完成顺序，故障记录只能推进到前三次聚集结束。
`blocked` 中每个三元组依次给出被阻塞的调用、成员进程和该进程等待的调用。
`drain` 给出允许按记录超时返回和重试时的可行顺序。这些顺序由模型计算得出，
无法据此测量后端的实际完成时间。

### 格式与证明范围

`gloo-overlap-v1` 记录包含 `format`、`groups`、`streams` 三个字段。
`groups` 按建组顺序保存各组的 v1 记录。重叠组检查器支持五种整组通信，
点对点的 `send_recv` 使用原有 v1 检查器。`streams` 按全局进程编号索引，
空闲进程对应空列表。指令为 `[类别, 组号, 组内轮次]`，编号均从零开始。
`timeout` 的第四项为正整数，表示等待上限，单位为毫秒。

重叠组检查器先解码 JSON 字符串，再将各组记录交给 v1 检查器。
例如，在嵌入的组记录中，`"all_\u0067ather"` 和 `"all_gather"` 表示同一操作。
单独使用 v1 检查器时，操作名须写成未转义的形式。
解码后相同的键会被判为重复键。证书绑定原始文件字节，因此更换写法后须重新生成证书。

每个成员在给定的 `[组号, 组内轮次]` 上只能有以下三种调用历史之一。

* `sync` 提交后立即等待。
* `submit`、`wait` 配对异步句柄和相应返回。
* `submit`、`timeout`、`retry` 记录一次等待超时和后续成功重试。

组内每个成员必须按轮次提交全部调用，不同句柄的等待可以交错。
单文件上限 64 KiB，最多四个进程、四个组、每组四轮、共 12 次整组通信，
每进程 36 条指令，每个缓冲区八个元素。

[Overlap.lean](Overlap.lean) 定义了理想执行模型。当且仅当**每个组员都能越过之前的等待，
到达这次提交**时，该调用才能完成。已完成的调用保持完成，所以执行其他调用
不会使就绪调用失去资格。`succeeds_iff` 利用这一性质证明贪心搜索成功与存在完整执行等价。

* `OverlapReplay.result` 推出各组的 v1 语义、组员身份、句柄配对及组内提交顺序。
  它还证明存在一个每次调用恰好完成一次的可执行序列，且任意尚未结束的完成集合
  都能再推进一步。`Progress.extend` 给出有限步完成的后续序列。
  这些结论同时适用于严格等待与按记录返回两种解释。
* 拒绝原因为 `wait_cycle` 时，`OverlapReplay.cycle` 证明报告的依赖中存在非空有向环。
  `OverlapReplay.reachable` 精确刻画有哪些调用能在某种执行顺序下完成。
  本例在严格等待下无论怎样调度，连一次归约也无法完成。
  `blockedBy_sound` 证明报告中的每个等待依赖在任意完成顺序下都是必要条件。
* 故障记录的 `OverlapReplay.recovery` 证明所有局部检查成立，严格等待下不存在完整执行，
  允许超时提前返回后可以全部完成。单有超时并不能推出循环等待。

[离线测试](tests/overlap_checks.py)穷举 512 个三进程程序各自的主机指令交错。
两种等待策略下，独立解释器、CLI 逻辑和内核复算结果均一致。
16 个阻塞程序中有 14 个能借助超时完成。另一个[类型化反证](tests/OverlapControl.lean.in)
只交换相邻两条指令，没有增加超时事件。所有局部检查仍成立，载荷与计数均未改变，
但原证书的检查命题与最终结论都已不成立。

### 本地复现等待超时

使用上文指定的 Linux CPU 环境，固定 PyTorch 2.9.1+cpu 与 NumPy 2.3.5。
[采集程序](scripts/capture_overlap.py)使用回环接口和文件会合。
通信组超时上限为 20 秒，父进程另设 120 秒保护时限。输出目录需为空或尚不存在。

```sh
fresh=$(mktemp -d)
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 .venv/bin/python scripts/capture_overlap.py --out "$fresh"
for name in overlap overlap-alt overlap-cycle; do
    cmp "examples/$name.json" "$fresh/$name.json"
done
```

`scripts/check.sh --gloo` 还运行 `--extended`，改变提前等待的进程、聚集顺序
与缓冲区宽度，共 21 次实验、126 次整组通信。十次注入的提前等待均发生真实超时并恢复，
恢复后各组的完整观测值与相应正例逐项相同。

## 可信边界

证明以完整且归属准确的类型化观测值为起点，信任记录采集、通信组身份、时序与应用的
原始意图。字节比对、两套 JSON 解析和构建环境位于内核证明之外。证书无法确定文件来源，
也无法查出所有进程共同漏记的完整轮次。连续调用或元素若完全相同，仅凭观测值无法区分。
求和按数学整数计算，输出必须在指定类型范围内。v1 检查器按单个已完成的组验证。
重叠组证明还假定单进程顺序记录完整、超时观测准确、异步提交不阻塞、缓冲区独立，
且所有成员提交后即可完成。未覆盖中间溢出、浮点、标签、隐藏屏障、设备流依赖、
资源上限、调度公平性、实际运行时限及通信后端实现。

[Apache-2.0](LICENSE)

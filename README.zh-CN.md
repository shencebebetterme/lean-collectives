# Lean Collectives 通信记录验证

[English](README.md) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md) · [MoE 联合案例](https://github.com/shencebebetterme/lean-moe-routing) · [Apache-2.0](LICENSE)

用 Lean 4 复核 PyTorch Distributed 的实际通信记录。检查器逐进程核对通信组、操作顺序、数据类型、数量和元素去向，覆盖六种通信操作和不均匀的 AllToAll 分片。

[复验命令与证明](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-collectives)

## 运行

通过 Elan 使用 Lean 4.35.0，无需外部 Lean 依赖。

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

相邻目录放置 MoE 仓库后可检查共同格式的两份记录。

```sh
.lake/build/bin/collectives ../lean-moe-routing/examples/ep-transport.json
.lake/build/bin/collectives ../lean-moe-routing/examples/ep-transport-bad.json
```

两份记录均忠实传送所给缓冲区。第二份在收发两端同步交换了两个作业的编号，
[MoE 检查器](https://github.com/shencebebetterme/lean-moe-routing)结合预期分发计划能拒绝这份记录。

## 可信边界

证明以完整且归属准确的类型化观测值为起点，信任记录采集、通信组身份、时序与应用的
原始意图。字节比对、两套 JSON 解析和构建环境位于内核证明之外。证书无法确定文件来源，
也无法查出所有进程共同漏记的完整轮次。连续调用或元素若完全相同，仅凭观测值无法区分。
求和按数学整数计算，输出必须在指定类型范围内。未覆盖中间溢出、浮点、多组交错、标签、
活性、无死锁性及通信后端实现。

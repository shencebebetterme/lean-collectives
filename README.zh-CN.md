# Lean Collectives 通信记录验证

[English](README.md) · [Lean 项目黄页](https://github.com/shencebebetterme/lean-portfolio) · [MoE 联合案例](https://github.com/shencebebetterme/lean-moe-routing) · [Apache-2.0](LICENSE)

[错误分片样例](examples/bad-split.json)中，各进程的收发总量都对，展平后的数据也符合预期。
但进程 0 向进程 1 发送了两个元素，进程 1 只把其中一个元素记到了进程 0 名下。
检查器会指出发生矛盾的有向通信边。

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
每缓冲区 64 个元素。较大样例可能需要额外的内核资源。

## 内核复验

```sh
.lake/build/bin/collectives --emit-lean examples/gloo.json > /tmp/CollectivesReplay.lean
lake env lean -DwarningAsError=true /tmp/CollectivesReplay.lean
```

成功生成接受或拒绝证书都返回 0，CI 判定请使用普通模式。请核对证书字面量与目标记录。
Lean 内核通过 `decide +kernel` 复算结论，正例还对每个适用轮次和接收端导出重建定理。

[形式化模型](Collectives.lean)证明参与组、轮数、操作及类型一致性。
`accepted_regular` 给出四种无需分片的操作的参考结果。
`accepted_transfer` 证明按前缀和计算的发送和接收位置均存在且值相同。
`reassemble` 证明包含空片段的完整分片可拼回原缓冲区。
`accepted_output` 进一步按源进程顺序重建整个接收缓冲区，排除空洞和尾部多余元素。

## 本地验证与 PyTorch 差分测试

```sh
scripts/check.sh
python3.13 -m venv .venv
.venv/bin/python -m pip install -r requirements-gloo.txt
PYTHON=.venv/bin/python scripts/check.sh --gloo
```

离线测试依赖 Lean 和 Python 3.10+，审计公理、运行 leanchecker、逐个篡改 42 个输出元素、
测试元数据和错误格式，复验两种结论，并检查被修改的正例证书无法通过。
可选的 Linux CPU 测试用[真实 PyTorch Gloo](scripts/gloo.py)在回环接口上通信，
通过文件会合。它逐字节复现[三进程记录](examples/gloo.json)，再分别用 2、3、4 个进程
各运行 72 轮，变换两种类型、宽度、分片和广播根进程。

相邻目录放置 MoE 仓库后可检查共同格式的两份记录。

```sh
.lake/build/bin/collectives ../lean-moe-routing/examples/ep-transport.json
.lake/build/bin/collectives ../lean-moe-routing/examples/ep-transport-bad.json
```

两份记录均忠实传送所给缓冲区。第二份在收发两端同步交换了两个作业的编号，
[MoE 检查器](https://github.com/shencebebetterme/lean-moe-routing)结合预期分发计划能拒绝这份记录。

## 可信边界

证明以完整且归属准确的类型化观测值为起点，信任记录采集、JSON 解析、通信组身份、
时序与应用的原始意图。数据相同的连续调用可能无法区分，值相同的元素也无法仅靠数值区分。
求和按数学整数计算，输出必须在指定类型范围内。未覆盖中间溢出、浮点、多组交错、标签、
活性、无死锁性及通信后端实现。

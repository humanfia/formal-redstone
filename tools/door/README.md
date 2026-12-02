# 3×3 半无痕活塞门验证器

目标类别是 **smallest semi seamless 3×3 piston door**。提交一份 Redstone Bench 方块表，验证器在 Java 版 26.3 主世界里实际操作输入，检查门板、门框、通道和活塞搬运，再把同一扇门放入四周填实的长方体空腔重测。通过报告中的 `contained_box.volume` 是这份设计已经跑通的体积上界。

## 运行与复核

在仓库根目录运行以下命令。需要 Python 3.11 或以上版本，路径中须有 JDK 25 的 `java`、`javac` 和 `jar`。第一次会下载与本仓库一致的 Mojang 服务端并校验 SHA-1。已有的 `MC_HOME/server.jar` 可以复用，也可用 `--cache 目录` 指定缓存。每批测试使用新的本地世界，沿用本仓库真服记录器的 Minecraft EULA 设置。[真服记录器](../harness/README.md)

```sh
python tools/door/verify.py tools/door/examples/quartz-3x3.json --evidence .door-evidence/quartz-example
python tools/door/verify.py tools/door/examples/bench-seed.json --evidence .door-evidence/bench-example
python tools/door/verify.py tools/door/examples/quartz-3x3.json --replay .door-evidence/quartz-example
```

第一条应通过。示例的架构、布线和实测 contained 体积均为 **7×8×1 = 56**，完整开门外观在操作后第 38 个游戏刻形成，关门正面在第 19 刻形成。十字红石粉和中继器接法均能驱动这扇门。第二条应以退出码 1 结束，报告首个不符格 `[10,10,3]` 的实际材质为石头。石英正例由 Redstonepedia 的 `e78k-h5-41b` 改材质、平移得到。反例保留了 Redstone Bench 发布的种子。[正例原设计](https://github.com/vjeux/redstonepedia/blob/2cc4dd2f8/designs/piston-door-3x3/archive/e78k-h5-41b.txt) · [上游种子](https://github.com/adamholter/redstone-bench/blob/7665bb3da0d3f2317894a4c2edf36fbc62876c33/seeds/door_3x3.json) · [来源与许可](examples/NOTICE)

`--evidence` 需要一个新目录，里面会保存原始提交、生成的场景、逐刻轨迹、文件 SHA-256 和 `verdict.json`。`--replay` 使用存档里的测试参数，核对提交、场景和轨迹，再离线重算结果。要独立验证来源，可从同一提交重新运行真服。退出码 0 表示通过，1 表示在本次协议中失败，2 表示输入、运行环境或需要人工核实的表示问题。失败包含阶段、游戏刻以及可定位的坐标或规则。

## 判定规则

| 项目 | 在世界里检查的条件 |
| --- | --- |
| 门型 | 竖直、水平通行的普通 3×3 门。门板占同一平面的九格。单片门是常见设计，多层布线也可提交。 |
| 开门 | 通道从两端贯通，九格全为空气。每个通道截面的两壁、地板和天花板均为石英。门板平面共有十二格面邻门框，四个对角不属于门框。 |
| 关门 | 九格全部由活塞运入石英，沿声明的正面通道看不到线路。按已确认的 SEMI 分级，关门时背面可以露线，开关动画中可以看到机械。 |
| 材料 | “实体方块”指红石导体。本任务把可见门板和门框具体定为 `minecraft:quartz_block`。玻璃、红石块、灯、沙和 TNT 门各有自己的类别。 |
| 输入 | 一个拉杆、石按钮或木按钮，一次真实使用完成一次切换。检查表面输入和持续支撑。输入器本身免计，连接线路的输入方块计入。 |
| 重复性 | 默认执行三次完整往返。每次给 400 游戏刻完成动作，终态连续保持至少 40 刻，并错开后续点击时刻。另在填实世界中长时间保持起始输入，检查是否自行开关。 |
| 搬运 | 每次关门追踪全部九格石英的搬入，每次开门追踪全部九格的搬出。真服记录每个活塞搬运的来源和目的格，同一游戏刻内已结束的搬运也有证据。 |
| 输入加分 | 另起相同世界，分别用红石粉和中继器从原输入面供电。实际跑通任一替代接法即得 `bonus`。已测接法都失败时记 `input_bug`，保留直接输入的通过结果。空间不足或无法支撑的接法标为 `untested`。 |

原文 §2.1.4 表中，SEMI 要求开门和关门正面无痕。§3 规定输入、正常生存条件和长期可靠性。§4.2 描述体积与排除项，§5 给出门框、通道、线路和稳定状态的定义。本任务采用补充口径，按 contained 体积比较候选，替代输入记为加分，接受同一版本生存中可获得的稳定异常状态。[Squid Records 规则原文](https://docs.google.com/document/d/1kDNXIvQ8uAMU5qRFXIk6nLxbVliIjcMu1MjHjLJrRH4/edit)

上游提供了提交格式、门洞坐标、逐刻运行方式和多轮参数。上游 `#rsb:door` 接受玻璃、红石灯等材料，检查九格门洞和走道，按运行中占用过的包围盒计分。这些条件会放过开门露出侦测器的门框，也测不到外墙对粘连、供电或 BUD 的影响。[上游任务](https://github.com/adamholter/redstone-bench/blob/7665bb3da0d3f2317894a4c2edf36fbc62876c33/tasks/door_3x3.json) · [上游裁判](https://github.com/adamholter/redstone-bench/blob/7665bb3da0d3f2317894a4c2edf36fbc62876c33/bench/verify.py) · [门板材料表](https://github.com/adamholter/redstone-bench/blob/7665bb3da0d3f2317894a4c2edf36fbc62876c33/datapack/rsb/data/rsb/tags/block/door.json)

## 三种体积

- **架构体积** `open_layout` 取稳定开门时参与本次机械动作的活塞本体和伸出头的最小轴对齐包围盒。图一的机械覆盖横向九格、竖向五格、厚一格，故为 45。底部只有门框，尺寸到最下面一排活塞为止。一次轨迹可以识别动作，逐个拆除仍可工作的冗余活塞需要另作设计分析。
- **布线体积** `open_wiring` 在稳定开门时测量提交的布线、活塞、支撑及需计入的实体。排除石英门框、装饰性通道衬面和输入器。其余提交的方块按电路组成计量，提交时应去除无关装饰。若多次开门时部件位置不同，报告覆盖已观测开门状态的各轴范围。
- **Contained 体积** `contained_box` 来自真服填实后的重放。石质外壳在候选盒的六面均至少厚 13 格，超过一次活塞推动上限。穿过测试世界的 3×3 通道保留，静态衬面用石英，外部输入端口单独放置。外侧实体导电、邻块更新以及粘液或蜂蜜的粘连由游戏处理。移动的粘性块在所触及的外侧面需要一格净空，单片两侧都贴边就增加两层。静止在外侧的粘性块可以保持一格厚。实体使用真服碰撞箱，实际可在填实外层运行时记录 §4.2 的贴边例外，涉及生存放置的情况列入复核。

同时报告 `swept_wiring`，便于核对原文 §4.2 的全程尺寸。过渡时门板可以穿过门洞。默认先试观测到的线路和移动净空构成的盒子，含实体时还会试完整碰撞箱。可提交 `contained_box` 直接检验具体尺寸，或用 `--search` 按体积从小到大试基础盒六面各加零或一格的 64 种组合以及完整碰撞箱。如果小盒仅有贴边放置待复核，会继续试能直接计分的盒。一次通过给出该设计在已测安放方式下的可行上界。

## 提交格式

完整输入可直接改自[石英样例](examples/quartz-3x3.json)。`blocks` 是有序的 `{"pos":[x,y,z],"state":"minecraft:..."}` 列表，`input` 指向列表中的操作器。坐标是整数，东、上、南分别为 +x、+y、+z。默认门洞左下坐标为 `[10,10,3]`，正面向北。可选字段如下。

| 字段 | 用法 |
| --- | --- |
| `start`、`placement` | 起始态为 `open` 或 `closed`。默认 `normal` 按列表顺序放置并触发原版更新。`raw` 用于已经搭好的精确方块状态。运行期间裁判只点击输入器。 |
| `door` | 例如 `{"origin":[10,10,3],"front":"north"}`。正面可取四个水平方向。`origin` 总是门板横向坐标及高度最小的一格。 |
| `frame_fill` | 列出展示图中省去的固定石英框格。它们从第一刻起就存在，也会被活塞推动或接收更新。已有侦测器的位置不能用这个字段覆盖。提交闭门快照时，应留出开门过程中才会由活塞填上的框格。 |
| `contained_box` | 含两端坐标的 `{"min":[8,7,3],"max":[14,14,3]}`。尺寸顺序为世界坐标 x、y、z。框或输入器落在包围盒内时，几何上仍占已有尺寸。 |
| `entities`、`survival_evidence` | 实体有 `type`、小数坐标 `pos`，可加布尔型 `data`，支持 `NoAI`、`NoGravity`、`Silent`。原版决定各实体实际识别的标签。可用文字或链接记录同版本生存构造方法。悬空压力板、绊线钩、常亮侦测器以及可在生存中取得的特殊实体允许进入物理测试。 |
| `inventory` | 箱子、漏斗、投掷器等容器方块可带 `"inventory":[{"slot":0,"item":"minecraft:stone","count":1}]`。裁判只在搭建时设置物品。 |

## 检查范围

真服使用加载的区块、晴天、正常推进的时间和随机刻。测试范围及实体观测均受记录器边界约束。用 `--cycles`、`--deadline`、`--hold` 可检查更慢的门或延长观察期。超时报告保留最后不符的方块，便于区分慢动作和稳定的错误终态。

`passed` 表示该提交通过报告中列出的有限实验。通过且 `review` 为空的门可以自动计分。普通矿车、静态容器配重和可在生存搭建的悬空绊线钩都能进入这一流程。服务端核对物品堆叠并记录实际碰撞箱。若观测到生物 AI，验证器会在相同空腔内停用 AI 再测开关及静置；对照失败时需要补充 AI 可靠性证据。两次相同门态之间储量净减少、外界振动可能到达传感器、真实终态通道中的隐形实体，以及超出自动判定的生存放置会留下具体复核项。`survival_evidence` 原样随报告提供给复核者。

原文 §3 对无限次使用、任意等待后的可靠性、读档独立性及玩家干扰另有要求。有限测试记录观测到的行为，纪录的全球最优性和最早日期也须分别证明。[Squid Records §§3–6](https://docs.google.com/document/d/1kDNXIvQ8uAMU5qRFXIk6nLxbVliIjcMu1MjHjLJrRH4/edit)

```sh
python tools/door/test_rules.py -v
python tools/door/live_checks.py -v
```

第一组检查门框、前后面、体积、原版输入格式和伪造端点等判例。第二组启动真服，对照贴墙与留空时粘液、蜂蜜的运动，检查静止蜂蜜的单片门、同刻完成的搬运、材质已修正但门框仍错误的上游种子，并重录本仓库原有的拉杆轨迹以核对兼容性。

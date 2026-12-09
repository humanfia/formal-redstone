# RedstoneCore 详细设计（草案）

状态：设计稿，wave 0 骨架已落地（分支 `redstone-core`）。

> **2026-12-09 已拍板的决定（覆盖下文中与之冲突的内容）**
> - Q1/Q2/Q6：`Choice := Unit`；调色板只服务 3×3 门；模块文档用英文。
> - Q3：repeater 输入 = 在 `d.input` 放一个朝向 `d.support` 的 1 档中继器，由其背后放置/移除红石块驱动。
> - Q4：社区规则要求生存建造历史，所以 `survivalStep` = 生存放置 / 生存破坏 / 游戏刻。建造期间不限制实体：
>   掉落用 `DropMode.ignore`（物品不影响调色板方块，且 6000 刻后消失）；门运行期间掉落仍是越界（`DropMode.forbid`）。
> - Q5：完整模型与完整 conformance **直接删除**（git 历史保留）；`formal/Redstone` 本身就是新的子集模型。
>   因此 §6 的 bridge 不做；§7 的最小套件即 `conformance/data/scenarios` 现有内容。目标：用一个**可靠但不完备**的"原版红石子集"取代 `vanilla := sorry`，
让 `RedstoneProps` 中的命题成为可证明的数学陈述；同时把 conformance 收缩到子集所需的最小范围。

---

## 0. 结论先行

| 决策 | 内容 |
|---|---|
| D1 新包 | `formal/RedstoneCore`：只依赖 Lean，与 `formal/Redstone` 无代码依赖 |
| D2 语义 | 部分函数：`step : Level → Option Level`。`some` = 保证与游戏一致；`none` = 越出子集，不做猜测 |
| D3 调色板 | 约 25 种方块，见 §2；只服务"无实体的活塞门"一类问题，每加一种须写理由 |
| D4 状态 | 时间平移不变（计划刻存剩余延迟，而非绝对时刻），静止的门是 `step` 的不动点 |
| D5 世界 | 有限覆盖层 + 背景函数 + 声明的活动区域；写到区域外 → `none` |
| D6 规格 | `Java26_3` 泛化为 `Game`；**删除 `vanilla`**；构造 `core : Game` |
| D7 环境 | `Choice := Unit`，理由放在调色板上（§5.3） |
| D8 建造 | 只允许"生存放置"动作序列，要实现放置逻辑；破坏方块暂不允许（§5.4） |
| D9 Conformance | 新建最小套件 `conformance/core/`：按机制的小场景，复杂机构不进 CI（§7） |
| D10 第一个里程碑 | 不含 sorry 地证明 `Achievable core .record .noEntities 56`（现有纪录门） |

---

## 1. 可靠性契约（整套设计的地基）

对子集内任意状态 `l`：

> **(S)** `Core.step l = some l'` ⇒ 原版 Java 26.3 生存世界中，从 `l` 对应的世界经过一个游戏刻，恰好得到 `l'` 对应的世界
> （只比较调色板可观测的部分：方块状态、移动活塞的方块实体、计划刻、方块事件）。

(S) 不是 Lean 定理（游戏不在 Lean 里），而是**唯一的信任假设**，写在 `TRUST.md` 中，由 §7 的最小
conformance 支撑。所有 Lean 定理都关于 `core`；"在真实游戏中也成立"是 (S) 下的推论。

### 1.1 哪些命题能从 core 搬到游戏

| 规格中的形状 | 在 core 上成立 ⇒ 在游戏中成立？ |
|---|---|
| `∃ 门/盒子/建造`（`Achievable`、`Attains`、两个开放问题） | ✅ 能 |
| `∀ l, ready s l → …`（`ready` 由证明者选） | ✅ 能 |
| `∀ cs : List Choice` | ✅ 能，前提是 §5.3 的论证成立 |
| 下界：`ExactMinimum`、`ExactFastest` 的 `∀ u, …` | ❌ 不能，只能叫"子集内极值" |

两个开放问题都是"打破纪录"的存在命题，方向正确。规格文档要明写：下界只在子集内有意义。

### 1.2 什么时候返回 `none`（越界清单）

凡是游戏会做、而 core 不打算精确建模的事，一律返回 `none`，绝不近似。初版清单：

1. 读到或写入调色板外的方块状态；
2. 任何会生成实体的路径：方块被破坏并掉落（生存默认 `block_drops = true`），活塞推动
   `pushReaction = destroy` 的方块，等等；
3. 写入活动区域之外（§3.3），或超出建筑高度 y ∈ [-64, 319]；
4. 资源界限：嵌套深度 512、连锁更新 1,000,000、每刻计划刻 65,536；
5. 红石火把烧毁：60 刻内切换 ≥ 8 次就返回 `none`，不建模烧毁本身；
6. 移动活塞（`moving_piston`）的支撑形状被查询时（例如附着在移动方块上的拉杆、火把、
   红石线要检查 `canSurvive`）。初版直接返回 `none`，之后可按 `progress ∈ {0, ½, 1}` 精化；
7. 被推动的方块在移动中碰到实体：子集内没有实体，所以不会发生。

`none` 的语义作用：状态取 `Option Level`，`none` 使 `Mounted`/`Fits`/`Appears` 全部为假。
于是任何会越界的设计都**自动不合格**，而不会被错误模拟。

---

## 2. 调色板（初版）

| 类别 | 方块 | 理由 |
|---|---|---|
| 背景 | `air`、`stone`、`quartz_block` | 门板与墙必须是石英；石头作外部填充（`Exterior`） |
| 结构 | `glass`、`obsidian`、`stone_slab`（上/下/双）、`white_glazed_terracotta` | 透明不导电、不可推、红石线可放的半砖、不被粘的可推方块 |
| 导线 | `redstone_wire`、`redstone_block`、`target` | `target` 会让线强制连接 |
| 元件 | `redstone_torch`、`redstone_wall_torch`、`repeater`、`comparator`、`observer` | 门电路的全部逻辑元件；比较器只用于读其他元件的信号（不放容器） |
| 活塞 | `piston`、`sticky_piston`、`piston_head`、`moving_piston`、`slime_block`、`honey_block` | 包括 B36、粘连、黏液与蜂蜜互不粘 |
| 输入 | `lever`、`stone_button`、`oak_button` | 记录用输入；木按钮无实体时只是 30 刻的按钮 |
| 探针 | `redstone_lamp` | 现有 conformance 场景大量用它作输出探针；无随机刻，光照不影响子集 |

**明确排除**（及原因）：

- 压力板、绊线、侦测铁轨、幽匿感测体：对实体敏感，会破坏 §5.3 的论证；
- 容器、漏斗、发射器：涉及物品与方块实体；
- 流体、火、重力方块；
- 会被活塞破坏的方块。

**必须保留且精确**（门的纪录正是靠这些"怪异"特性）：

- 准连接（QC）与 BUD；
- 邻居更新顺序与形状更新；
- 方块事件顺序，0 刻脉冲，活塞短脉冲"吐块"；
- 计划刻优先级；
- 侦测器的 2 刻延迟与链式反应；
- 中继器锁存。

"怪异但不需要"与"怪异且必需"的分界，是每次扩展调色板时要做的判断。

**需要在 Lean 中验证的调色板事实**（放在 §6 的 bridge 里，用 `decide` 对完整模型的生成表求值）：

- 调色板内没有随机刻方块（`attrs.randomlyTicks = false`）；
- 推动反应（`push`）、导体性（`conductor`）、面坚固性与完整模型一致。

---

## 3. 状态与世界

### 3.1 方块

`Core.Block` 是一个小归纳类型，每个构造子带上该方块需要的属性。例如：

```lean
inductive Block
  | air | stone | quartz | glass | obsidian | terracotta (f : Horizontal)
  | slab (t : SlabType) | redstoneBlock | target (power : Fin 16) | lamp (lit : Bool)
  | wire (n e s w : Side) (power : Fin 16)
  | torch (lit : Bool) | wallTorch (f : Horizontal) (lit : Bool)
  | repeater (f : Horizontal) (delay : Fin 4) (locked powered : Bool)
  | comparator (f : Horizontal) (mode : CompMode) (powered : Bool)
  | observer (f : Direction) (powered : Bool)
  | piston (sticky : Bool) (f : Direction) (extended : Bool)
  | head (sticky : Bool) (f : Direction) (short : Bool)
  | moving (sticky : Bool) (f : Direction)
  | slime | honey
  | lever (face : AttachFace) (f : Horizontal) (powered : Bool)
  | button (wood : Bool) (face : AttachFace) (f : Horizontal) (powered : Bool)
```

属性（导体、推动反应、面坚固）是 `Block` 上的 `def`。用 `match` 而不是生成表，kernel 求值成本低。

### 3.2 Level（时间平移不变）

```lean
structure Level where
  world       : World                       -- §3.3
  movers      : PosMap MovingPiston         -- 仅 moving_piston 的方块实体
  ticks       : List SchedTick              -- 剩余延迟 `delay`，不是绝对时刻
  blockEvents : List BlockEvent
  comparators : PosMap (Fin 16)             -- 比较器输出信号（方块实体里唯一需要的字段）
  torchLog    : List (Pos × Nat)            -- 火把熄灭记录的"年龄"，只用于触发 §1.2-5 的 none
  -- 一刻之内的工作状态（刻与刻之间恒为空）：
  updateStack : List NeighborUpdate
  ...
```

- **没有** `gameTime`、RNG、实体、光照、天气、日夜、流体刻、掉落开关。
- 活塞发声时会抽 RNG（`nextFloat`），它只影响 RNG 自身，子集里没有任何东西读 RNG，所以略去。
  这一条要写进 `TRUST.md`。
- 计划刻的排序计数器 `subTickCount` 在刻边界规范化（按现有顺序重编号为 0..n-1）。
  于是**静止状态在字面上是不动点**：`step l = some l`。这是 D10 能用 `decide` 证明的关键。
- `MovingPiston.progress` 用 `Fin 3`（0、½、1 三档），不用 `Rat`。

### 3.3 World

```lean
structure World where
  region     : Box               -- 活动区域
  cells      : PosMap Block      -- 区域内的方块
  background : Pos → Block       -- 区域外，只读
```

- 在区域外写入 → `none`；在区域外读取 → `background p`。
- 引理（结构上显然）：`step l = some l'` ⇒ 区域外 `blockAt` 不变。
- 有了它，`Fits` 中 contained 模式的 `∀ p, Exterior … p = some block → …` 就拆成两部分：
  区域内有限检查（`decide`），区域外由上面的引理得到。`Exterior` 天然就是一个可计算的 `background`。

---

## 4. 引擎

从 `formal/Redstone` **精简复制**，保留游戏类名与方法名，方便与 Java 源码对照：

| Core 模块 | 来源 | 处理方式 |
|---|---|---|
| `Core.Monad` | `Mechanics/Behaviour` | `M := ReaderT Env (StateT Level Option)`，失败即 `none`；`Behaviour` 只保留 signal、directSignal、analogSignal、canSurvive、neighborChanged、onPlace、affectNeighborsAfterRemoval、updateShape、tick、triggerEvent、useWithoutItem、getStateForPlacement、setPlacedBy |
| `Core.Update` | `Mechanics/Update` | 保留 setBlock、邻居更新器（栈 + `multi`）、形状更新、updateNeighbourForOutputSignal；删除掉落、经验、实体、战利品（约 1216 → 约 450 行） |
| `Core.Power` | `Mechanics/Power` | 基本原样 |
| `Core.PistonMotion` + `Core.Piston` | 同名模块 | 删除实体推动和 Float；`progress` 用 `Fin 3` |
| `Core.Dust/Torch/Diode/Repeater/Comparator/Observer/Lever/Button/Lamp/Target` | 同名组件 | 删去调色板外的分支 |
| `Core.Tick` | `Mechanics/Tick` | 阶段：计划刻 → 方块事件 → 方块实体（移动活塞）；删除流体、随机刻、实体阶段 |
| `Core.Place` | **新写** | 生存放置（§5.4） |

粗估：引擎约 3–4k 行，加上放置约 0.5k 行，规格适配约 0.5k 行。对比现在的 `formal/Redstone`
约 9.2 万行（其中生成表约 4.5 万行）。

每刻还要输出规格需要的两样东西：

- `during`：每个方块事件之后的视图快照；
- `pistonLoads`：本刻成功登记的移动活塞方块实体。

---

## 5. 规格改写（`RedstoneProps`）

### 5.1 泛化与删除

- `Java26_3` 改名为 `Game`，字段不变，文档改为"一个解释"。
- **删除 `Spec/Vanilla.lean`**。
- 新增 `Spec/Core.lean`：`def core : Game := …`，是完全可计算的定义。
- `RedstoneProps` 改为依赖 `RedstoneCore`，不再依赖 `Redstone`。`View`、`mountFace`、
  `resolvedTransport`、`decodeMove` 改用 Core 的类型。
- 两个开放问题改为关于 `core`：

  ```lean
  theorem smallest_noEntities : ∃ n < 56, Achievable core .record .noEntities n := sorry
  ```

  这里剩下的 `sorry` 是"证明缺失"（开放问题本身），而不是"定义缺失"。
  CI 检查：`#print axioms` 中，除这两个定理外不允许出现 `sorryAx`；`core` 及其依赖必须干净。

### 5.2 `core` 的各字段

| 字段 | 定义 |
|---|---|
| `State` | `Option Core.Level` |
| `Choice` | `Unit` |
| `survivalStart` | 空区域；背景为空气（地面也可以是石头，待定） |
| `survivalStep` | 一个放置动作（§5.4）或一个游戏刻 |
| `enclose s ext` | 把 `background` 换成 `ext`（`none` 处保留原背景）；区域内不变 |
| `view` | 方块来自 world；`entities := []`；`wiringCell` 由方块种类决定（非空气、非背景石英） |
| `tick d h act () s` | 若 `act`，先施加输入（§5.5），再走一个 `Core.step` |

### 5.3 为什么 `Choice := Unit` 可以接受

原规格要求门在"任意合法环境选择"下都能工作，包括玩家走过通道、外部激活。在子集中：

1. 调色板中没有对实体敏感的方块，所以玩家的位置不影响任何方块的演化；
2. Java 中活塞推玩家不会改变方块结果；
3. 雷击生火、生物破坏等"环境事件"连原规格也必须排除，否则任何门都不合格
   （通道里出现一团火，`Clear` 就不成立）。

因此 `Unit` 不是额外的弱化，而是把原规格没有写清的部分写死。这一条写进 `TRUST.md`，作为第二个信任点。

### 5.4 生存可建造性

- **不能**用"所有方块都是可放置状态、且世界静止"的静态判据：它不可靠。
  例如一个伸出但未充能的活塞是静止的，但生存中造它需要先充能再撤掉能源，撤能源的那一下就会触发收回。
- 采用动态判据：从 `survivalStart` 出发，执行"放置"与"游戏刻"组成的序列。
  - 放置 = `getStateForPlacement`（参数：点击面、玩家水平朝向、俯仰决定的六向朝向、点击高度）
    + `setBlock(flags=11)` + `setPlacedBy`（活塞在这里会调用 `checkIfExtend`）。
  - 放置的位置必须可替换（空气）。
- **初版不允许破坏方块**：生存中破坏会掉出物品实体，有 10 刻拾取延迟，期间可能被活塞推动。
  如果某扇门的建造必须拆临时方块，再扩展（例如要求拆除点周围 N 刻内无活塞运动，或者最小化地建模物品实体）。
- 放置逻辑在现有完整模型中也**没有**实现（`useItemOn` 不放方块），所以 conformance 要新增 `place` 动作（§7.3）。

### 5.5 输入装置（需要拍板，见 §9-Q3）

- **direct**：对 `d.input` 执行 `use`（拉杆切换；按钮按下，20 或 30 刻后自动弹起）。
- **repeater**：建议定义为"在 `d.input` 处放一个朝向 `d.support` 的 1 档中继器，由其后方一个外部红石块的放置/移除来驱动"。
  这一层的具体化会影响时间常数，但对所有门相同，在比较中抵消（原规格 "The unit against a stopwatch" 已说明）。

---

## 6. Core 与完整模型的关系（bridge）

完整模型 `formal/Redstone` **保留不删**，降为对拍的参照（oracle），不再承担证明的任务。

- 新建 `conformance/bridge`（Lake 包，依赖 `Redstone` 和 `RedstoneCore`）：
  - `embed : Core.Level → Redstone.Level`；
  - §2 末尾那些调色板事实的 `decide` 证明；
  - 差分模糊测试：随机生成调色板内的小世界，比较 `embed (Core.step l)` 与
    `Redstone.Rules.step (embed l)`；core 返回 `none` 的情况不比较。
- 远期（可选）：在 Lean 中证明 refinement 定理
  `Core.step l = some l' → Redstone.step (embed l) = embed l'`。
  证出来以后，(S) 就退化为"完整模型在调色板上可靠"，可以借用完整模型的全部 conformance。
  这是锦上添花，不在关键路径上。

---

## 7. Conformance 收缩（回应"现在管得太宽"）

### 7.1 原则

1. **先定子集，再定检查。** 检查的对象是 §1 的契约 (S)，不是"像游戏一样多"。
2. **每个场景只测一个机制**，场景尽量小（通常不超过 4×4×4，不超过 40 刻）。
   复杂机构（整扇门、计算电路）不进核心 CI：一扇门出错时无法定位是哪条机制错了，而其中的每条机制都已有单独的场景。
3. **只在 core 返回 `some` 的部分比较。** 场景里出现 core 返回 `none` 的情况，算"越界"，单独统计；
   越界不算失败，但要有专门的场景确认 core 确实在该越界的地方越界。
4. **场景从机制清单生成，不从历史积累。** 每个机制对应清单里的一行，每行写明覆盖它的场景；
   清单本身就是 core 覆盖了什么的文档。

### 7.2 机制清单（初版骨架）

| # | 机制 | 典型场景 |
|---|---|---|
| M1 | 红石线信号衰减、连接形状、上下坡、被方块切断 | 线 × 导体/玻璃/半砖 |
| M2 | 强充能/弱充能、导体传递 | 拉杆→方块→线 / 灯 |
| M3 | 火把熄灭/点亮的 2 刻延迟、更新顺序 | 火把 + 方块 + 线 |
| M4 | 中继器延迟 1–4 档、锁存、脉冲延长 | |
| M5 | 比较器比较/相减、侧面输入、1 刻延迟 | |
| M6 | 侦测器检测形状/状态变化、2 刻脉冲、链式反应 | |
| M7 | 活塞伸出/收回、QC、BUD | |
| M8 | 粘性活塞 0 刻脉冲吐块、短脉冲 | |
| M9 | 推动结构解析：12 方块上限、黏液/蜂蜜粘连、黑曜石阻挡、带釉陶瓦 | |
| M10 | B36 移动方块的落位时机、`finalTick` | |
| M11 | 计划刻优先级与同刻顺序、方块事件顺序 | |
| M12 | 按钮（石 20 刻/木 30 刻）、拉杆 | |
| M13 | 放置逻辑：每种方块的朝向与初始状态、放置后的反应 | 新动作 `place` |
| M14 | 越界：掉落、火把烧毁、写出区域 | 确认返回 `none` |

### 7.3 来源与工作量

- 现有 13933 个场景中，只用 §2 调色板、无实体、无特殊设置、只用 `use/set/destroy` 的有 **2422** 个。
  分布：`piston` 793、`comparator` 407、`repeater` 406、`observer` 262、`torch` 253、`dust` 130、
  `button` 93、`lever` 61，以及 `piston-door` 6 个等。
  从中按 §7.1-2 挑出小而单一的场景，作为初始的 core 套件即可，不需要全部纳入。
- 其中 `destroy` 一律带 `drop=false`，而生存中破坏会掉落：在 core 里 `destroy` 只作为场景布置动作，不作为生存动作。
- 新增：`place` 动作（recorder 要用假玩家执行 `BlockItem.useOn`），对应 M13；以及 M14 的越界场景。
- 新建 `conformance/core/`：自己的 runner（复用 `Runner/Json`、`Trace`、`Compare` 的格式代码）。
  CI 只跑这一套。
- 现有完整套件与 `formal/Redstone` 一起冻结为参照，不再要求随核心演进。是否最终删除，之后再定。

---

## 8. 里程碑

| 阶段 | 产出 | 验收 |
|---|---|---|
| P0 | `RedstoneCore` 骨架：Block、Level、World、M、Update、Power | `lake build` 通过 |
| P1 | 组件 M1–M12 + Tick | core 套件中从现有场景挑出的部分全部一致 |
| P2 | `Place` + recorder 的 `place` 动作 + M13/M14 | 新场景一致 |
| P3 | 规格改写：`Game`、`core`、删除 `vanilla`、更新两个开放问题 | CI 中 `#print axioms` 检查通过 |
| P4 | **D10**：把 SacredRedstone 的 56 格门编码出来，证明 `Achievable core .record .noEntities 56` | 不含 sorry；证明过程主要是 `decide`/`rfl` |
| P5 | bridge 差分模糊测试；可选的 refinement 定理 | |

P4 是对规格本身的检验：如果现有纪录门在 core 上都证不出合格，说明规格（或 core 的越界清单）过严，要先修。

---

## 9. 待拍板的问题

- **Q1** `Choice := Unit` 加上 §5.3 的论证，是否接受？
- **Q2** 调色板范围：只服务 3×3 门（§2），还是留出更广的扩展口？
  建议先只做门；`Block` 用归纳类型，扩展只需要加构造子。
- **Q3** repeater 输入装置按 §5.5 的建议具体化，是否可以？
- **Q4** 建造初版不允许破坏方块，是否可以？会不会排除掉 56 格纪录门？需要先看它的建造过程。
- **Q5** 完整模型 `formal/Redstone` 与现有完整 conformance 是冻结为参照，还是直接移出主分支？
- **Q6** 文档语言：本稿为中文讨论稿；落地时模块文档沿用仓库惯例（英文、Java 类名）？

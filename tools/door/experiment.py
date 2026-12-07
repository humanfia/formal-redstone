"""Compile a submission to real-server scenarios. Only the judge supplies actions."""

from dataclasses import dataclass
import math

from model import AIR, DIRECTIONS, QUARTZ, STONE, Box, RecorderLimit, add, properties


# A piston cannot push a chain of thirteen ordinary blocks.
SHELL = 13


@dataclass(frozen=True)
class Protocol:
    cycles: int
    deadline: int
    hold: int

    def __post_init__(self):
        if min(self.cycles, self.deadline, self.hold) < 1:
            raise ValueError("cycles, deadline and hold must be positive")

    def phases(self, start):
        end = self.deadline + self.hold
        yield start, 0, end
        target = start
        for index in range(1, 2 * self.cycles + 1):
            target = "open" if target == "closed" else "closed"
            begin = end + 1
            # Change the input on different tick phases on successive uses.
            end = begin + self.deadline + self.hold - 1 + index % 3
            yield target, begin, end

    def for_build(self, build):
        period = build.cycle_period
        cycles = max((self.cycles + period - 1) // period, 2 if period > 1 else 1) * period
        deadline = max(self.deadline, build.transition_ticks)
        if (2 * cycles + 1) * (deadline + self.hold + 2) > 100_000:
            raise RecorderLimit("requested observation exceeds this recorder's 100000-tick trace budget")
        return Protocol(cycles, deadline, self.hold)


def remote_fixture(build, kind, approach=None):
    """A second player control drives the original input face through dust or a repeater."""
    inp, outward = build.input, build.outward
    on = properties(build.cells[inp]).get("powered", "false")
    axis = DIRECTIONS[outward]
    blocks = {}
    if kind == "dust":
        if outward == "down":
            raise ValueError("dust needs top-face support")
        signal = 15 if on == "true" else 0
        blocks[inp] = (f"minecraft:redstone_wire[east=side,north=side,power={signal},"
                       "south=side,west=side]")
        if outward != "up":
            blocks[add(inp, DIRECTIONS["down"])] = STONE
        anchor = add(inp, axis)
    elif kind == "repeater":
        # A repeater's facing points toward its source. For a vertical input
        # it strongly powers an ordinary block on the original input face.
        vertical = outward in ("up", "down")
        side = (approach or build.door.front) if vertical else outward
        back = DIRECTIONS[side]
        diode = add(inp, back) if vertical else inp
        if diode != inp:
            blocks[inp] = QUARTZ
        blocks[add(diode, DIRECTIONS["down"])] = STONE
        blocks[diode] = f"minecraft:repeater[facing={side},powered={on}]"
        anchor = add(diode, back)
    else:
        raise ValueError(f"unknown input fixture {kind}")
    blocks[anchor] = QUARTZ
    driver = add(anchor, DIRECTIONS["up"])
    blocks[driver] = f"{build.device}[face=floor,facing=north,powered={on}]"
    return blocks, driver


class Experiment:
    def __init__(self, build, protocol, cavity=None, remote=None, idle=False, disable_mob_ai=False,
                 approach=None, day_time=6000, wait_ticks=0, resume=False, random_tick_speed=3,
                 visit_sources=(), use_delay=0):
        self.build = build
        self.protocol = protocol
        self.cavity = cavity
        self.idle = idle
        self.disable_mob_ai = disable_mob_ai
        self.day_time = day_time
        self.random_tick_speed = random_tick_speed
        self.visit_sources = visit_sources
        self.kind = "direct"
        self.probe = build.input
        self.fixture = {}
        # Explicit air in a Bench list cannot carve extra holes in the solid surround.
        cells = {p: s for p, s in build.cells.items() if s != AIR or not cavity or cavity.contains(p)}
        if remote:
            self.kind = remote
            self.fixture, self.probe = remote_fixture(build, remote, approach)
            for p in self.fixture:
                if p != build.input and (p in cells or p in build.frame_fill or cavity.contains(p)):
                    raise ValueError(f"no room outside the cavity for the {self.kind} adapter at {p}")
            del cells[build.input]
            cells.update(self.fixture)
        self.cells = cells
        door = build.door
        corners = [build.extent.lo, build.extent.hi, *door.frame(), build.support, *cells]
        if cavity:
            corners.extend([cavity.lo, cavity.hi])
        self.world = Box.around(corners).padded(SHELL)
        limits = Box((-96, -64, -96), (223, 319, 223))
        if not limits.contains(self.world.lo) or not limits.contains(self.world.hi) or math.prod(self.world.dimensions()) > 16_000_000:
            raise RecorderLimit("world plus its 13-block surround exceeds the recorder's observed region")
        self.depths = door.layers(self.world)
        self.machine_depths = door.layers(build.extent)
        self.walls = set(build.frame_fill)
        for d in self.depths:
            for p in door.frame(d):
                if d not in self.machine_depths or (cavity and not cavity.contains(p)):
                    self.walls.add(p)
        self.phases = list(protocol.phases(build.start))
        if idle == "opposite":
            target, begin, _ = self.phases[1]
            self.phases = [self.phases[0], (target, begin, max(self.phases[-1][2], begin + wait_ticks))]
        elif idle:
            self.phases = [(build.start, 0, max(self.phases[-1][2], wait_ticks))]
        if use_delay:
            self.phases = [(state, begin + use_delay if begin else 0, end + use_delay)
                           for state, begin, end in self.phases]
        self.wait_phase = self.phases[-1] if idle else None
        if idle and resume:
            target, _, end = self.phases[-1]
            for _ in range(2):
                target = "open" if target == "closed" else "closed"
                begin = end + 1
                end = begin + protocol.deadline + protocol.hold
                self.phases.append((target, begin, end))

        if self.phases[-1][2] > 100_000:
            raise RecorderLimit("requested observation exceeds this recorder's 100000-tick trace budget")

    def scenario(self, name):
        build, door = self.build, self.build.door
        fills = []
        if self.cavity:
            fills.extend((self.world.fill(STONE), self.cavity.fill(AIR)))
            tunnel = Box.around([door.cell(0, 0, self.depths.start), door.cell(2, 2, self.depths.stop - 1)])
            fills.append(tunnel.fill(AIR))
        # These blocks are present before the first tick, including hand-filled
        # display omissions. A failed door is never repaired between phases.
        fills.extend(Box(p, p).fill(QUARTZ) for p in sorted(self.walls))
        blocks = []
        for p, state in self.cells.items():
            entry = {"pos": p, "state": state}
            if p in build.block_data:
                entry["nbt"] = build.block_data[p]
            blocks.append(entry)
        actions = [{"tick": tick, "type": "use", "pos": self.probe, "face": "up"}
                   for _, tick, _ in self.phases if tick]
        if self.visit_sources:
            state, begin, end = self.wait_phase
            # Stand on the quartz floor of the reachable passage, after this endpoint
            # settled. Keep the test player separate from submitted door entities.
            positions = set()
            for source in self.visit_sources:
                u, _, d = door.local(source)
                if state == "closed":
                    d = max(1, d) if d >= 0 else min(self.machine_depths.start - 1, d)
                positions.add(door.cell(min(2, max(0, u)), 0, d))
            for i, pos in enumerate(sorted(positions)):
                actions.append({"tick": begin + self.protocol.deadline + self.protocol.hold + 1 + 24 * i,
                                "type": "visit", "pos": pos})
            actions.append({"tick": end, "type": "leave"})
        return {"name": name, "ticks": self.phases[-1][2],
                **({"disableMobAI": True} if self.disable_mob_ai else {}),
                "box": {"min": self.world.lo, "max": self.world.hi},
                "placement": build.placement, "inputProbe": self.probe,
                "settings": {"advanceTime": True, "randomTickSpeed": self.random_tick_speed, "blockDrops": True,
                             **({"dayTime": self.day_time} if self.day_time != 6000 else {})},
                "fill": fills, "blocks": blocks, "entities": build.entities,
                "actions": sorted(actions, key=lambda a: a["tick"])}

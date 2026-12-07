"""Translate submitted initial contents into vanilla NBT, including entity passengers."""

import json
import math
import re
import struct

ID = re.compile(r"minecraft:[a-z0-9_]+")
TECHNICAL = set("command_block repeating_command_block chain_command_block structure_block "
                "structure_void jigsaw barrier light test_block test_instance_block".split())
SURVIVAL_LOCATION = {"bedrock", "end_portal_frame", "end_gateway", "end_portal",
                     "reinforced_deepslate", "budding_amethyst"}
COMMAND_ENTITIES = {"command_block_minecart", "command_block", "player", "block_display",
                    "text_display", "item_display", "interaction", "marker"}


def snbt(value):
    if isinstance(value, dict):
        return "{" + ",".join((k if re.fullmatch(r"[A-Za-z0-9_+-]+", k) else json.dumps(k, ensure_ascii=False))
                              + ":" + snbt(v) for k, v in value.items()) + "}"
    if isinstance(value, list):
        return "[" + ",".join(map(snbt, value)) + "]"
    if type(value) is bool:
        return "1b" if value else "0b"
    if type(value) is int:
        if not -(2**63) <= value < 2**63:
            raise ValueError("NBT integer out of range")
        return str(value) if -(2**31) <= value < 2**31 else str(value) + "L"
    if type(value) is float and math.isfinite(value):
        return repr(value) + "d"
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=False)
    raise ValueError("NBT requires a string, finite number, boolean, list or object")


def identifier(value):
    if not isinstance(value, str) or not ID.fullmatch(value):
        raise ValueError(f"invalid Minecraft identifier: {value!r}")
    return value.removeprefix("minecraft:")


def check_stack(stack, where):
    if not isinstance(stack, dict):
        raise ValueError(f"expected an item stack at {where}")
    name = identifier(stack.get("id"))
    count = stack.get("count", 1)
    if type(count) is not int or not 1 <= count <= 99 or name == "air":
        raise ValueError(f"invalid stack of {name} at {where}")
    if name in TECHNICAL or name == "command_block_minecart":
        raise ValueError(f"operator item at {where}: {name}")
    if (name in SURVIVAL_LOCATION or name.endswith("_spawn_egg") or name.startswith("infested_")
            or name in {"spawner", "trial_spawner", "vault", "debug_stick", "knowledge_book",
                        "petrified_oak_slab", "frogspawn"}):
        raise ValueError(f"item unavailable in same-version survival at {where}: minecraft:{name}")
    components = stack.get("components", {})
    if not isinstance(components, dict):
        raise ValueError(f"expected item components at {where}")
    for key, value in components.items():
        if key == "minecraft:container":
            if not isinstance(value, list) or not all(isinstance(s, dict) and "item" in s for s in value):
                raise ValueError(f"expected nested container slots at {where}")
            for slot in value:
                check_stack(slot["item"], where)
        elif key in {"minecraft:bundle_contents", "minecraft:charged_projectiles"}:
            if not isinstance(value, list):
                raise ValueError(f"expected nested items at {where}")
            for item in value:
                check_stack(item, where)


def privileged_payload(value):
    if isinstance(value, list):
        return any(privileged_payload(v) for v in value)
    if not isinstance(value, dict):
        return False
    identifier = value.get("id")
    if isinstance(identifier, str) and identifier.removeprefix("minecraft:") in TECHNICAL | COMMAND_ENTITIES:
        return True
    if any(isinstance(value.get(k), str) and value[k] for k in ("Command", "command")):
        return True
    return any(privileged_payload(v) for v in value.values())


def plain_nbt(tag):
    """Read the recorder's typed JSON for policy checks. The original SNBT is placed unchanged."""
    if isinstance(tag, list):
        return [plain_nbt(v) for v in tag]
    if not isinstance(tag, dict):
        return tag
    kind, value = next(iter(tag.items()))
    if kind == "c":
        result = {k: plain_nbt(v) for k, v in value.items()}
        for key in ("NoAI", "NoGravity", "Silent"):
            if result.get(key) in (0, 1):
                result[key] = bool(result[key])
        return result
    if kind in ("f", "d"):
        return struct.unpack(">" + kind, bytes.fromhex(value))[0]
    if kind in ("B", "I", "L"):
        return list(map(int, value))
    return int(value)


def decode_entry(entry, decoded):
    raw = entry.get("nbt")
    if not isinstance(raw, str):
        return entry, None
    if "data" in entry:
        raise ValueError("duplicate initial data")
    data = decoded.get(raw)
    if data is None:
        data = json.loads(raw)
    entry = dict(entry, data=data)
    del entry["nbt"]
    return entry, raw.strip()


def encoded_entry(fields, entry, raw):
    if not raw:
        return snbt(fields)
    if "inventory" in entry:
        return raw[:-1] + ("," if entry["data"] else "") + "Items:" + snbt(fields["Items"]) + "}"
    return raw


def inventory(entries, where, *, native=False):
    if not isinstance(entries, list):
        raise ValueError(f"expected inventory list at {where}")
    slots, result = set(), []
    for entry in entries:
        if not isinstance(entry, dict):
            raise ValueError(f"expected inventory entry at {where}")
        if native:
            item = dict(entry)
        else:
            if entry.keys() - {"slot", "item", "count", "components"}:
                raise ValueError(f"unknown inventory entry field at {where}")
            item = {"Slot": entry["slot"], "id": entry["item"], "count": entry.get("count", 1)}
            if "components" in entry:
                item["components"] = entry["components"]
        slot = item.get("Slot")
        if type(slot) is not int or slot < 0 or slot in slots:
            raise ValueError(f"invalid or duplicate inventory slot at {where}")
        check_stack(item, where)
        slots.add(slot)
        result.append(item)
    return result


def initial_contents(entry, name, where, *, entity=False):
    if "data" in entry and "nbt" in entry:
        raise ValueError(f"duplicate initial data at {where}")
    data = entry.get("data", entry.get("nbt", {}))
    if not isinstance(data, dict):
        raise ValueError(f"provide initial data as a JSON object at {where}")
    data = dict(data)
    if "inventory" in entry and "Items" in data:
        raise ValueError(f"duplicate inventory at {where}")
    if "inventory" in entry:
        data["Items"] = inventory(entry["inventory"], where)
    elif "Items" in data:
        data["Items"] = inventory(data["Items"], where, native=True)
    stack_fields = {"Item", "item", "Book", "book", "RecordItem", "record_item", "SaddleItem"}
    for key in stack_fields & data.keys():
        check_stack(data[key], where)
    if "Passengers" in data:
        if not entity or not isinstance(data["Passengers"], list):
            raise ValueError(f"expected entity passengers at {where}")
        riders = []
        for passenger in data["Passengers"]:
            if not isinstance(passenger, dict):
                raise ValueError(f"expected passenger compound at {where}")
            rider = dict(passenger)
            eid = rider.pop("id", None)
            rider_data = entity_contents({"type": eid, "data": rider}, where)
            riders.append({"id": eid, **rider_data})
        data["Passengers"] = riders
    if privileged_payload(data):
        raise ValueError(f"operator payload in initial data at {where}")
    if entity and "id" in data and identifier(data["id"]) != name:
        raise ValueError(f"conflicting entity type in initial data at {where}")
    if entity:
        for key in ("NoAI", "NoGravity", "Silent"):
            if key in data and (type(data[key]) not in (bool, int) or data[key] not in (0, 1)):
                raise ValueError(f"{key} requires a boolean at {where}")
        if "Air" in data and (type(data["Air"]) is not int or not -32768 <= data["Air"] <= 32767):
            raise ValueError(f"Air requires a signed short at {where}")
        for key, size in (("Rotation", 2), ("Motion", 3)):
            if key in data:
                vector = data[key]
                if not isinstance(vector, list) or len(vector) != size or not all(
                        type(v) in (int, float) and math.isfinite(v) for v in vector):
                    raise ValueError(f"invalid {key} at {where}")
                data[key] = list(map(float, vector))
        if "Inventory" in data:
            if not isinstance(data["Inventory"], list):
                raise ValueError(f"expected entity Inventory list at {where}")
            for stack in data["Inventory"]:
                check_stack(stack, where)
        if "equipment" in data:
            if not isinstance(data["equipment"], dict):
                raise ValueError(f"expected entity equipment compound at {where}")
            for stack in data["equipment"].values():
                if stack:
                    check_stack(stack, where)
    # The original compound (including typed SNBT and passenger data) goes to the
    # vanilla loader. Saved fields are not a list of construction requirements.
    return data


def entity_contents(entry, where):
    name = identifier(entry.get("type"))
    if name in COMMAND_ENTITIES:
        raise ValueError(f"operator command entity: {name}")
    if name in {"spawner_minecart", "giant", "illusioner"}:
        raise ValueError(f"entity unavailable in same-version survival at {where}: {name}")
    data = initial_contents(entry, name, where, entity=True)
    if name == "item" and "Item" not in data:
        raise ValueError("an initial dropped item needs its Item stack")
    if name == "falling_block" and "BlockState" in data:
        if not isinstance(data["BlockState"], dict):
            raise ValueError(f"expected falling block state at {where}")
        block = identifier(data["BlockState"].get("Name"))
        if block in TECHNICAL:
            raise ValueError(f"operator falling block: {block}")
    return data

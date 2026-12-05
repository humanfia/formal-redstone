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


def check_stack(stack, review, where):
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
        review.append(f"check same-version survival availability of minecraft:{name} at {where}")
    components = stack.get("components", {})
    if not isinstance(components, dict):
        raise ValueError(f"expected item components at {where}")
    for key, value in components.items():
        if key == "minecraft:container":
            if not isinstance(value, list) or not all(isinstance(s, dict) and "item" in s for s in value):
                raise ValueError(f"expected nested container slots at {where}")
            for slot in value:
                check_stack(slot["item"], review, where)
        elif key in {"minecraft:bundle_contents", "minecraft:charged_projectiles"}:
            if not isinstance(value, list):
                raise ValueError(f"expected nested items at {where}")
            for item in value:
                check_stack(item, review, where)
        elif key not in {"minecraft:damage", "minecraft:custom_name", "minecraft:dyed_color",
                         "minecraft:enchantments", "minecraft:stored_enchantments", "minecraft:potion_contents",
                         "minecraft:writable_book_content", "minecraft:written_book_content"}:
            review.append(f"check survival provenance of item component {key} on {name} at {where}")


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


def inventory(entries, review, where, *, native=False):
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
        check_stack(item, review, where)
        slots.add(slot)
        result.append(item)
    return result


def initial_contents(entry, name, review, where, *, entity=False):
    if "data" in entry and "nbt" in entry:
        raise ValueError(f"duplicate initial data at {where}")
    data = entry.get("data", entry.get("nbt", {}))
    if not isinstance(data, dict):
        raise ValueError(f"provide initial data as a JSON object at {where}")
    data = dict(data)
    if "inventory" in entry and "Items" in data:
        raise ValueError(f"duplicate inventory at {where}")
    if "inventory" in entry:
        data["Items"] = inventory(entry["inventory"], review, where)
    elif "Items" in data:
        data["Items"] = inventory(data["Items"], review, where, native=True)
    stack_fields = {"Item", "item", "Book", "book", "RecordItem", "record_item", "SaddleItem"}
    for key in stack_fields & data.keys():
        check_stack(data[key], review, where)
    if "Passengers" in data:
        if not entity or not isinstance(data["Passengers"], list):
            raise ValueError(f"expected entity passengers at {where}")
        riders = []
        for passenger in data["Passengers"]:
            if not isinstance(passenger, dict):
                raise ValueError(f"expected passenger compound at {where}")
            rider = dict(passenger)
            eid = rider.pop("id", None)
            rider_data = entity_contents({"type": eid, "data": rider}, review, where)
            riders.append({"id": eid, **rider_data})
        data["Passengers"] = riders
        seats = (1 if name == "minecart" or name.endswith(("_chest_boat", "_chest_raft"))
                 else 2 if name.endswith(("_boat", "_raft")) else 0)
        if len(riders) > seats:
            review.append(f"check survival mounting of passengers on {name} at {where}")
    if "id" in data or privileged_payload(data):
        raise ValueError(f"operator payload or type override in initial data at {where}")
    ordinary = stack_fields | {"Items", "CustomName"}
    if entity:
        ordinary |= {"Passengers", "NoAI", "NoGravity", "Silent", "Rotation", "Motion",
                     "ChestedHorse", "PersistenceRequired", "Facing", "ItemRotation", "BlockState"}
        for key in ("NoAI", "NoGravity", "Silent"):
            if key in data and type(data[key]) is not bool:
                raise ValueError(f"{key} requires a boolean at {where}")
        for key in ("NoGravity", "Silent"):
            if data.get(key):
                review.append(f"check survival construction of {name} with {key} at {where}")
        # Fully saved ordinary entities may carry their neutral vanilla flags explicitly.
        for key in ("Invulnerable", "HasVisualFire", "Glowing", "FallFlying"):
            if data.get(key) == 0:
                ordinary.add(key)
        if "Health" in data and type(data["Health"]) in (int, float) and math.isfinite(data["Health"]):
            ordinary.add("Health")  # Checked against this living entity's actual maximum.
        if name not in {"item", "experience_orb"} and type(data.get("Age")) is int:
            ordinary.add("Age")  # Vanilla breeding and growth use signed game ticks.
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
                check_stack(stack, review, where)
            if name in {"villager", "wandering_trader", "allay", "piglin", "piglin_brute"}:
                ordinary.add("Inventory")
        if "equipment" in data:
            if not isinstance(data["equipment"], dict):
                raise ValueError(f"expected entity equipment compound at {where}")
            for stack in data["equipment"].values():
                if stack:
                    check_stack(stack, review, where)
            ordinary.add("equipment")
        if name in {"item", "experience_orb"}:
            timers = (("Age", 5999), ("PickupDelay", 40)) if name == "item" else (("Age", 5999),)
            for key, limit in timers:
                if type(data.get(key)) is int and 0 <= data[key] <= limit:
                    ordinary.add(key)
    else:
        ordinary |= {"Page", "page", "last_interacted_slot", "TransferCooldown"}
        if name == "comparator" and type(data.get("OutputSignal")) is int and 0 <= data["OutputSignal"] <= 15:
            ordinary.add("OutputSignal")
        for key in ("Page", "page", "last_interacted_slot", "TransferCooldown"):
            if key in data and (type(data[key]) is not int or data[key] < -1 or
                                key == "TransferCooldown" and data[key] > 8):
                review.append(f"check survival value of {key} on {name} at {where}")
    for key in sorted(data.keys() - ordinary):
        review.append(f"check survival construction of {name} with {key} at {where}")
    return data


def entity_contents(entry, review, where):
    name = identifier(entry.get("type"))
    if name in COMMAND_ENTITIES:
        raise ValueError(f"operator command entity: {name}")
    if name in {"spawner_minecart", "giant", "illusioner"}:
        review.append(f"check same-version survival construction of {name} at {where}")
    data = initial_contents(entry, name, review, where, entity=True)
    if name == "item" and "Item" not in data:
        raise ValueError("an initial dropped item needs its Item stack")
    if name == "falling_block" and "BlockState" in data:
        if not isinstance(data["BlockState"], dict):
            raise ValueError(f"expected falling block state at {where}")
        block = identifier(data["BlockState"].get("Name"))
        if block in TECHNICAL:
            raise ValueError(f"operator falling block: {block}")
        if not (block.endswith(("_concrete_powder", "_anvil")) or block in
                {"sand", "red_sand", "gravel", "anvil", "dragon_egg", "suspicious_sand", "suspicious_gravel"}):
            review.append(f"check survival source of falling {block} at {where}")
    return data

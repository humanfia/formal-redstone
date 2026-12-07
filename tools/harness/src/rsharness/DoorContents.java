package rsharness;

import java.util.HashSet;
import java.util.List;
import java.util.Set;
import net.minecraft.core.RegistryAccess;
import net.minecraft.core.registries.BuiltInRegistries;
import net.minecraft.core.component.DataComponents;
import net.minecraft.nbt.CompoundTag;
import net.minecraft.nbt.NbtOps;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.tags.ItemTags;
import net.minecraft.util.ProblemReporter;
import net.minecraft.world.Container;
import net.minecraft.world.entity.AgeableMob;
import net.minecraft.world.entity.Entity;
import net.minecraft.world.entity.EquipmentSlot;
import net.minecraft.world.entity.ExperienceOrb;
import net.minecraft.world.entity.LivingEntity;
import net.minecraft.world.entity.SlotAccess;
import net.minecraft.world.entity.animal.allay.Allay;
import net.minecraft.world.entity.animal.equine.AbstractChestedHorse;
import net.minecraft.world.entity.animal.fox.Fox;
import net.minecraft.world.entity.decoration.ArmorStand;
import net.minecraft.world.entity.item.ItemEntity;
import net.minecraft.world.entity.npc.InventoryCarrier;
import net.minecraft.world.item.ItemStack;
import net.minecraft.world.item.Items;
import net.minecraft.world.item.enchantment.Enchantment;
import net.minecraft.world.item.enchantment.ItemEnchantments;
import net.minecraft.world.item.crafting.AbstractCookingRecipe;
import net.minecraft.world.item.crafting.RecipeType;
import net.minecraft.world.item.crafting.SingleRecipeInput;
import net.minecraft.world.level.block.entity.AbstractFurnaceBlockEntity;
import net.minecraft.world.level.block.entity.BlastFurnaceBlockEntity;
import net.minecraft.world.level.block.entity.BlockEntity;
import net.minecraft.world.level.block.entity.CampfireBlockEntity;
import net.minecraft.world.level.block.entity.ChiseledBookShelfBlockEntity;
import net.minecraft.world.level.block.entity.JukeboxBlockEntity;
import net.minecraft.world.level.block.entity.LecternBlockEntity;
import net.minecraft.world.level.block.entity.SmokerBlockEntity;
import net.minecraft.world.level.storage.TagValueOutput;

/** Load the requested slots through the same inventories that vanilla reads during ticking. */
final class DoorContents {
   private DoorContents() {}

   static void load(Object holder, CompoundTag tag, ServerLevel level, String where, Set<String> observations) {
      if (holder instanceof BlockEntity block && tag.contains("id")
            && !BuiltInRegistries.BLOCK_ENTITY_TYPE.getKey(block.getType()).toString().equals(tag.getStringOr("id", ""))) {
         throw new IllegalArgumentException("conflicting block entity type at " + where);
      }
      Container container = holder instanceof Container c ? c
            : holder instanceof InventoryCarrier carrier ? carrier.getInventory() : null;
      if (tag.contains("Items")) {
         if (container == null && !(holder instanceof LecternBlockEntity)
               && !(holder instanceof CampfireBlockEntity) && !(holder instanceof AbstractChestedHorse)) {
            throw new IllegalArgumentException("no item inventory on " + holder);
         }
         Set<Integer> occupied = new HashSet<>();
         for (var entry : tag.getList("Items").orElseThrow()) {
            CompoundTag supplied = entry.asCompound().orElseThrow();
            int slot = supplied.getIntOr("Slot", -1);
            if (slot < 0 || !occupied.add(slot)) {
               throw new IllegalArgumentException("invalid or duplicate inventory slot " + slot);
            }
            ItemStack stack = stack(supplied, level.registryAccess(), where, observations);
            if (!ordinarySlot(holder, slot, stack, level)) {
               if (holder instanceof LecternBlockEntity || holder instanceof ChiseledBookShelfBlockEntity
                     || holder instanceof JukeboxBlockEntity) {
                  throw new IllegalArgumentException("item cannot be inserted in this vanilla holder at " + where + ": " + stack.getItem());
               }
               observations.add("nonstandard inventory placement of " + stack.getItem() + " in slot " + slot + " at " + where);
            }
            SlotAccess access = null;
            if (container != null && slot < container.getContainerSize()) {
               if (stack.getCount() <= container.getMaxStackSize(stack)) {
                  access = container.getSlot(slot);
               }
            } else if (holder instanceof LecternBlockEntity lectern && slot == 0 && stack.getCount() == 1) {
               access = SlotAccess.of(lectern::getBook, lectern::setBook);
            } else if (holder instanceof CampfireBlockEntity fire && slot < fire.getItems().size() && stack.getCount() == 1) {
               access = SlotAccess.forListElement(fire.getItems(), slot);
            } else if (holder instanceof AbstractChestedHorse horse && slot < horse.getInventorySize()) {
               access = horse.getSlot(500 + slot);
            }
            if (access == null) {
               throw new IllegalArgumentException("invalid inventory stack at slot " + slot + " on " + holder);
            }
            if (!ItemStack.matches(access.get(), stack)) {
               access.set(stack.copy());
            }
            if (!ItemStack.matches(access.get(), stack)) {
               throw new IllegalArgumentException("invalid inventory stack at slot " + slot + " on " + holder);
            }
         }
      }
      verifyStoredStacks(holder, tag, level.registryAccess(), where, observations);
      if (holder instanceof Entity entity) {
         if (tag.contains("Air") && entity.getAirSupply() != tag.getIntOr("Air", Integer.MIN_VALUE)) {
            throw new IllegalArgumentException("vanilla did not load the requested Air at " + where);
         }
         boolean despawns = entity instanceof ItemEntity || entity instanceof ExperienceOrb;
         if (tag.contains("Health")) {
            float health = tag.getFloatOr("Health", -1);
            if (entity instanceof LivingEntity living && health != living.getHealth()) {
               throw new IllegalArgumentException("vanilla did not load the requested Health at " + where);
            }
            boolean ordinaryHealth = entity instanceof LivingEntity living
                  ? health > 0 && health <= living.getMaxHealth()
                  : despawns && health >= 1 && health <= 5 && health == (int)health;
            if (!ordinaryHealth) {
               observations.add("nonstandard saved health at " + where);
            }
         }
         if (tag.contains("Age") && !despawns) {
            int age = tag.getIntOr("Age", Integer.MIN_VALUE);
            if (!(entity instanceof AgeableMob animal) || age < -24000 || age > 6000 || age != animal.getAge()) {
               observations.add("nonstandard saved age at " + where);
            }
         }
         var riders = tag.getListOrEmpty("Passengers");
         if (riders.size() != entity.getPassengers().size()) {
            throw new IllegalArgumentException("entity did not load its requested passengers");
         }
         for (int i = 0; i < riders.size(); i++) {
            load(entity.getPassengers().get(i), riders.get(i).asCompound().orElseThrow(), level, where + " passenger " + i, observations);
         }
      }
   }

   private static void verifyStoredStacks(Object holder, CompoundTag requested, RegistryAccess registries, String where, Set<String> observations) {
      var singles = List.of("Item", "item", "Book", "book", "RecordItem", "record_item", "SaddleItem");
      if (singles.stream().noneMatch(requested::contains) && !requested.contains("Inventory") && !requested.contains("equipment")) return;
      CompoundTag saved;
      if (holder instanceof BlockEntity block) {
         saved = block.saveWithoutMetadata(registries);
      } else {
         var output = TagValueOutput.createWithContext(ProblemReporter.DISCARDING, registries);
         ((Entity)holder).saveWithoutId(output);
         saved = output.buildResult();
      }
      for (String key : singles) {
         if (requested.contains(key)) compareStack(requested, saved, key, registries, where, observations);
      }
      if (requested.contains("equipment")) {
         var gear = requested.getCompound("equipment").orElseThrow();
         for (String slot : gear.keySet()) {
            compareStack(gear, saved.getCompoundOrEmpty("equipment"), slot, registries, where, observations);
            if (holder instanceof LivingEntity living && !gear.getCompoundOrEmpty(slot).isEmpty()) {
               var position = EquipmentSlot.byName(slot);
               var item = living.getItemBySlot(position);
               var equippable = item.get(DataComponents.EQUIPPABLE);
               boolean worn = equippable != null && equippable.slot() == position
                     && living.canUseSlot(position) && equippable.canBeEquippedBy(living.typeHolder());
               boolean held = position == EquipmentSlot.MAINHAND && (living instanceof ArmorStand || living.canPickUpLoot()
                     || living instanceof Allay || living instanceof Fox);
               if (!worn && !held) observations.add("nonstandard equipped stack in " + slot + " at " + where);
            }
         }
      }
      if (requested.contains("Inventory")) {
         var stacks = requested.getList("Inventory").orElseThrow();
         var stored = saved.getListOrEmpty("Inventory");
         if (stacks.size() != stored.size()) throw new IllegalArgumentException("entity did not load its inventory at " + where);
         for (int i = 0; i < stacks.size(); i++) {
            var expected = stack(stacks.getCompound(i).orElseThrow(), registries, where, observations);
            var actual = ItemStack.CODEC.parse(registries.createSerializationContext(NbtOps.INSTANCE), stored.get(i)).getOrThrow();
            if (!ItemStack.matches(expected, actual)) throw new IllegalArgumentException("inventory differs at " + where);
         }
      }
   }

   private static void compareStack(CompoundTag requested, CompoundTag saved, String key, RegistryAccess registries, String where, Set<String> observations) {
      var input = requested.getCompound(key).orElseThrow();
      if (input.isEmpty() && saved.getCompoundOrEmpty(key).isEmpty()) return;
      var expected = stack(input, registries, where, observations);
      var actual = saved.getCompound(key).flatMap(t -> ItemStack.CODEC.parse(registries.createSerializationContext(NbtOps.INSTANCE), t).result());
      if (actual.isEmpty() || !ItemStack.matches(expected, actual.get())) {
         throw new IllegalArgumentException("vanilla did not load the requested " + key + " stack at " + where);
      }
   }

   private static boolean ordinarySlot(Object holder, int slot, ItemStack stack, ServerLevel level) {
      if (holder instanceof LecternBlockEntity) return stack.is(ItemTags.LECTERN_BOOKS);
      if (holder instanceof ChiseledBookShelfBlockEntity) return stack.is(ItemTags.BOOKSHELF_BOOKS);
      if (holder instanceof JukeboxBlockEntity) return stack.has(DataComponents.JUKEBOX_PLAYABLE);
      var input = new SingleRecipeInput(stack);
      var recipes = level.getServer().getRecipeManager();
      if (holder instanceof CampfireBlockEntity) return recipes.getRecipeFor(RecipeType.CAMPFIRE_COOKING, input, level).isPresent();
      if (holder instanceof AbstractFurnaceBlockEntity furnace) {
         if (slot != 2) return furnace.canPlaceItem(slot, stack);
         var type = holder instanceof BlastFurnaceBlockEntity ? RecipeType.BLASTING
               : holder instanceof SmokerBlockEntity ? RecipeType.SMOKING : RecipeType.SMELTING;
         return recipes.getRecipes().stream().map(h -> h.value()).anyMatch(r ->
               r.getType() == type && r instanceof AbstractCookingRecipe cooking && ItemStack.isSameItemSameComponents(cooking.assemble(input), stack));
      }
      return true;
   }

   private static ItemStack stack(CompoundTag tag, RegistryAccess registries, String where, Set<String> observations) {
      ItemStack result = ItemStack.CODEC.parse(registries.createSerializationContext(NbtOps.INSTANCE), tag).getOrThrow();
      if (result.isEmpty() || result.getCount() != tag.getIntOr("count", 1) || result.getCount() > result.getMaxStackSize()) {
         throw new IllegalArgumentException("invalid inventory stack " + tag);
      }
      if (result.getMaxStackSize() > result.getItem().getDefaultInstance().getMaxStackSize()) {
         throw new IllegalArgumentException("stack capacity exceeds the vanilla item limit at " + where);
      }
      var components = tag.getCompoundOrEmpty("components");
      for (String kind : List.of("minecraft:container", "minecraft:bundle_contents", "minecraft:charged_projectiles")) {
         if (!components.contains(kind)) continue;
         for (var entry : components.getList(kind).orElseThrow()) {
            var nested = entry.asCompound().orElseThrow();
            stack(kind.equals("minecraft:container") ? nested.getCompound("item").orElseThrow() : nested, registries, where, observations);
         }
      }
      for (var type : List.of(DataComponents.CONTAINER, DataComponents.BUNDLE_CONTENTS, DataComponents.CHARGED_PROJECTILES,
                              DataComponents.POTION_CONTENTS, DataComponents.DAMAGE, DataComponents.WRITABLE_BOOK_CONTENT)) {
         if (result.has(type) && !result.getItem().components().has(type)) {
            observations.add("additional component " + type + " on " + result.getItem() + " at " + where);
         }
      }
      for (var type : List.of(DataComponents.ENCHANTMENTS, DataComponents.STORED_ENCHANTMENTS)) {
         var enchants = result.getOrDefault(type, ItemEnchantments.EMPTY);
         for (var e : enchants.keySet()) {
            if (enchants.getLevel(e) > e.value().getMaxLevel()) {
               throw new IllegalArgumentException("enchantment level exceeds the vanilla maximum at " + where);
            }
            if ((type == DataComponents.STORED_ENCHANTMENTS ? !result.is(Items.ENCHANTED_BOOK) : !e.value().isSupportedItem(result))
                  || enchants.keySet().stream().anyMatch(other -> !e.equals(other) && !Enchantment.areCompatible(e, other))) {
               observations.add("nonstandard enchantment combination on " + result.getItem() + " at " + where);
            }
         }
      }
      var potion = result.get(DataComponents.POTION_CONTENTS);
      if (potion != null && (!potion.customEffects().isEmpty() || potion.customColor().isPresent())) {
         observations.add("custom potion contents at " + where);
      }
      return result;
   }
}

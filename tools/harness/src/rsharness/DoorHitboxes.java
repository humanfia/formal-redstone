package rsharness;

import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;
import net.minecraft.core.registries.BuiltInRegistries;
import net.minecraft.server.level.ServerLevel;
import net.minecraft.world.entity.Entity;
import net.minecraft.world.entity.player.Player;
import net.minecraft.world.phys.AABB;

/** Real in-world poses that can disappear between two recorder samples. */
public final class DoorHitboxes {
   private static final ThreadLocal<Map<Entity, Set<AABB>>> POSES = new ThreadLocal<>();

   static void start() {
      if (!PatchRandomSupport.hitboxProbeReady) {
         throw new IllegalStateException("door entity hitbox observer was not installed");
      }
      POSES.set(new LinkedHashMap<>());
   }

   static void stop() {
      POSES.remove();
   }

   public static void leaving(final Object object) {
      var poses = POSES.get();
      if (poses == null) {
         return;
      }
      Entity entity = (Entity)object;
      // Vanilla also builds temporary entities while loading NBT or checking placement.
      if (entity instanceof Player || !(entity.level() instanceof ServerLevel level)
            || level.getEntity(entity.getId()) != entity) {
         return;
      }
      poses.computeIfAbsent(entity, ignored -> new LinkedHashSet<>()).add(entity.getBoundingBox());
   }

   static void writeFrame(final StringBuilder out) {
      var poses = POSES.get();
      out.append(",\"entityMotions\":[");
      boolean first = true;
      for (var entry : poses.entrySet()) {
         Entity entity = entry.getKey();
         for (AABB bounds : entry.getValue()) {
            if (!entity.isRemoved() && bounds.equals(entity.getBoundingBox())) {
               continue;
            }
            if (!first) {
               out.append(',');
            }
            first = false;
            out.append("{\"type\":");
            Json.str(out, BuiltInRegistries.ENTITY_TYPE.getKey(entity.getType()).toString());
            Recorder.writeBounds(out, bounds);
            out.append('}');
         }
      }
      out.append(']');
      poses.clear();
   }
}

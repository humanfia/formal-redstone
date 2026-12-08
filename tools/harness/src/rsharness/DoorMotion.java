package rsharness;

import net.minecraft.core.BlockPos;
import net.minecraft.world.level.block.piston.PistonMovingBlockEntity;

/** A read-only observer of vanilla piston construction on the scenario's server thread. */
public final class DoorMotion {
   private static final ThreadLocal<StringBuilder> EVENTS = new ThreadLocal<>();

   static void start() throws ClassNotFoundException {
      Class.forName(PistonMovingBlockEntity.class.getName());
      if (!PatchRandomSupport.motionProbeReady) {
         throw new IllegalStateException("a door scenario needs the =door Java agent option");
      }
      EVENTS.set(new StringBuilder());
   }

   static void stop() {
      EVENTS.remove();
      DoorHitboxes.stop();
   }

   public static void created(final Object observed) {
      StringBuilder events = EVENTS.get();
      if (events == null) {
         return;
      }
      PistonMovingBlockEntity piston = (PistonMovingBlockEntity)observed;
      BlockPos dest = piston.getBlockPos();
      if (!events.isEmpty()) {
         events.append(',');
      }
      if (piston.isSourcePiston()) {
         events.append("{\"base\":");
         Recorder.pos(events, piston.isExtending() ? dest.relative(piston.getDirection().getOpposite()) : dest);
      } else {
         events.append("{\"from\":");
         Recorder.pos(events, dest.relative(piston.getMovementDirection().getOpposite()));
         events.append(",\"to\":");
         Recorder.pos(events, dest);
         events.append(",\"state\":");
         Json.str(events, Recorder.formatState(piston.getMovedState()));
      }
      events.append('}');
   }

   static void writeFrame(final StringBuilder out) {
      StringBuilder events = EVENTS.get();
      out.append(",\"pistonMotions\":[").append(events).append(']');
      events.setLength(0);
   }
}

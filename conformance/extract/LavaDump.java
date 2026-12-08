import java.io.PrintWriter;
import net.minecraft.SharedConstants;
import net.minecraft.core.registries.BuiltInRegistries;
import net.minecraft.server.Bootstrap;
import net.minecraft.world.level.block.Block;
import net.minecraft.world.level.block.state.BlockState;

/**
 * Writes the blocks that lava sets fire to (`BlockState.ignitedByLava()`, a property of the
 * block that is in no data file), one id per line.
 *
 * Run by conformance/extract/gen_lava.py:  java -cp <classpath> conformance/extract/LavaDump.java out.txt
 */
public class LavaDump {
   public static void main(final String[] args) throws Exception {
      SharedConstants.tryDetectVersion();
      Bootstrap.bootStrap();
      try (PrintWriter out = new PrintWriter(args[0])) {
         for (Block block : BuiltInRegistries.BLOCK) {
            boolean any = false;
            boolean all = true;
            for (BlockState state : block.getStateDefinition().getPossibleStates()) {
               if (state.ignitedByLava()) {
                  any = true;
               } else {
                  all = false;
               }
            }

            if (any != all) {
               throw new IllegalStateException("ignitedByLava depends on the state of " + block);
            }

            if (any) {
               out.println(BuiltInRegistries.BLOCK.getKey(block));
            }
         }
      }

      System.exit(0);
   }
}

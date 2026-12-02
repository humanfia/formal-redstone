package rsharness;

import com.google.gson.JsonArray;
import com.google.gson.JsonParser;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import net.minecraft.nbt.TagParser;

/** Decode submission SNBT with the same parser used by the recorder, without launching a world. */
public final class DoorNbt {
   private DoorNbt() {}

   public static void main(String[] args) {
      try {
         var input = JsonParser.parseReader(new InputStreamReader(System.in, StandardCharsets.UTF_8)).getAsJsonArray();
         JsonArray result = new JsonArray();
         for (var value : input) {
            result.add(JsonParser.parseString(NbtJson.of(TagParser.parseCompoundFully(value.getAsString()))));
         }
         System.out.print(result);
      } catch (Exception error) {
         System.err.println(error.getMessage());
         System.exit(1);
      }
   }
}

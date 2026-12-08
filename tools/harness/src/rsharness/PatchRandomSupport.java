package rsharness;

import java.lang.classfile.ClassFile;
import java.lang.classfile.ClassModel;
import java.lang.classfile.ClassTransform;
import java.lang.classfile.CodeBuilder;
import java.lang.classfile.CodeElement;
import java.lang.classfile.CodeTransform;
import java.lang.classfile.MethodModel;
import java.lang.classfile.instruction.ReturnInstruction;
import java.lang.constant.ClassDesc;
import java.lang.constant.ConstantDescs;
import java.lang.constant.MethodTypeDesc;
import java.lang.instrument.ClassFileTransformer;
import java.lang.instrument.Instrumentation;
import java.security.ProtectionDomain;

/**
 * Java agent (the game jar is signed, so the class cannot simply be shadowed on the class path).
 * When net.minecraft.world.level.levelgen.RandomSupport is loaded, the body of
 * {@code generateUniqueSeed()} is replaced by {@code return SeedHook.next();}.
 * The optional door mode also observes vanilla piston construction on the server thread.
 */
public final class PatchRandomSupport {
   private static final String CLASS = "net/minecraft/world/level/levelgen/RandomSupport";
   private static final String MOVING_PISTON = "net/minecraft/world/level/block/piston/PistonMovingBlockEntity";
   static volatile boolean applied;
   static volatile boolean motionProbeReady;
   static volatile boolean hitboxProbeReady;

   public static void premain(final String args, final Instrumentation instrumentation) {
      instrumentation.addTransformer(new ClassFileTransformer() {
         @Override
         public byte[] transform(
            final ClassLoader loader, final String className, final Class<?> redefined, final ProtectionDomain domain, final byte[] bytes
         ) {
            try {
               if (CLASS.equals(className)) {
                  byte[] patched = patch(bytes);
                  applied = true;
                  return patched;
               }
               if ("door".equals(args) && "net/minecraft/world/entity/Entity".equals(className)) {
                  return observeEntityBounds(bytes);
               }
               if ("door".equals(args) && MOVING_PISTON.equals(className)) {
                  return observeMotions(bytes);
               }
               return null;
            } catch (Throwable t) {
               t.printStackTrace();
               return null;
            }
         }
      });
   }

   /** Record the current real pose before vanilla changes it or removes the entity. */
   private static byte[] observeEntityBounds(final byte[] bytes) {
      ClassFile cf = ClassFile.of();
      int[] found = {0};
      byte[] patched = cf.transformClass(cf.parse(bytes), ClassTransform.transformingMethodBodies(
         m -> (m.methodName().equalsString("setBoundingBox") && m.methodType().equalsString("(Lnet/minecraft/world/phys/AABB;)V"))
           || (m.methodName().equalsString("setRemoved") && m.methodType().equalsString("(Lnet/minecraft/world/entity/Entity$RemovalReason;)V")),
         new CodeTransform() {
            @Override
            public void atStart(final CodeBuilder code) {
               code.aload(0).invokestatic(ClassDesc.of("rsharness.DoorHitboxes"), "leaving",
                  MethodTypeDesc.of(ConstantDescs.CD_void, ConstantDescs.CD_Object));
               found[0]++;
            }

            @Override
            public void accept(final CodeBuilder code, final CodeElement element) {
               code.with(element);
            }
         }));
      hitboxProbeReady = found[0] == 2;
      return patched;
   }

   /** Observe even movements which vanilla finishes between two end-of-tick snapshots. */
   private static byte[] observeMotions(final byte[] bytes) {
      ClassFile cf = ClassFile.of();
      String descriptor = "(Lnet/minecraft/core/BlockPos;Lnet/minecraft/world/level/block/state/BlockState;"
         + "Lnet/minecraft/world/level/block/state/BlockState;Lnet/minecraft/core/Direction;ZZ)V";
      return cf.transformClass(cf.parse(bytes), ClassTransform.transformingMethodBodies(
         m -> m.methodName().equalsString("<init>") && m.methodType().equalsString(descriptor),
         (code, element) -> {
            if (element instanceof ReturnInstruction) {
               code.aload(0).invokestatic(ClassDesc.of("rsharness.DoorMotion"), "created",
                  MethodTypeDesc.of(ConstantDescs.CD_void, ConstantDescs.CD_Object));
               motionProbeReady = true;
            }
            code.with(element);
         }));
   }

   static byte[] patch(final byte[] original) {
      ClassFile classFile = ClassFile.of();
      ClassModel model = classFile.parse(original);
      MethodTypeDesc noArgsLong = MethodTypeDesc.of(ConstantDescs.CD_long);
      boolean[] found = new boolean[1];
      byte[] patched = classFile.transformClass(model, (builder, element) -> {
         if (element instanceof MethodModel method
            && method.methodName().equalsString("generateUniqueSeed")
            && method.methodType().equalsString("()J")) {
            found[0] = true;
            builder.withMethodBody(
               "generateUniqueSeed",
               noArgsLong,
               ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC,
               code -> code.invokestatic(ClassDesc.of("rsharness.SeedHook"), "next", noArgsLong).lreturn()
            );
         } else {
            builder.with(element);
         }
      });
      if (!found[0]) {
         throw new IllegalStateException("RandomSupport.generateUniqueSeed()J not found");
      }
      return patched;
   }
}

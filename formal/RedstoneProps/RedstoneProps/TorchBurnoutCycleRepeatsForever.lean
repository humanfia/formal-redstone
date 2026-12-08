import RedstoneProps.TorchBurnsOutAndRestarts
import RedstoneProps.ShiftInvariance

/-!
# The torch that burns out and restarts does so for ever

`formal/RedstoneProps/RedstoneProps/TorchBurnsOutAndRestarts.lean` has the circuit (a torch whose
signal comes back to its block through one repeater and two pieces of redstone dust), the 221 game
ticks after the torch is placed, and a cycle certificate: 220 game ticks take the level after game
tick 1 to itself, moved on in time. This file adds what the certificate alone does not say.

**The burn-out cycle repeats for ever** (`runs_for_ever`): for every number `n` of game ticks
after game tick 1, the torch is lit or out as it is after game tick `1 + n % 220` of the run;
and the model reaches no bound. So the torch flashes, burns out, stays dark for 160 game
ticks, restarts, and does the same again, without end.

It follows from the certificate because a game tick commutes with the time shift on the
levels of this clock (`ShiftInvariant.step_shift` in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`): stone, redstone dust, the repeater and
the redstone torch are all in the class that theorem is about (`calm`). The burn-out list of the
torch is the one thing here that reads the game time; it is part of the certificate, and the shift
moves its times.
-/

set_option Elab.async false

namespace Redstone.Theorems.Clock.ForeverTorchBurnout

open TorchBurnout

/-- `lit` reads the blocks, which the time shift leaves alone. -/
theorem lit_shift (l : Level) (dt dc : ℕ) : lit (l.shift dt dc) = lit l := rfl

assert_standard_axioms lit_shift

/-- The level the certificate `cycle` starts from is in the class of levels on which a game
tick commutes with the time shift. -/
theorem calm : ShiftInvariant.Calm (rules.runSchedule (schedule.take 1) circuit) := by
  rw [state_run_1]
  exact ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- **The burn-out cycle repeats for ever.** For every `n`, the torch `n` game ticks after
game tick 1 is lit or out as it is after game tick `1 + n % 220` of the run; and the model
reaches no bound. -/
theorem runs_for_ever (n : ℕ) :
    lit (rules.steps n (rules.runSchedule (schedule.take 1) circuit)) =
        lit (rules.runSchedule (schedule.take (1 + n % 220)) circuit) ∧
      (rules.steps n (rules.runSchedule (schedule.take 1) circuit)).overflow = false := by
  rw [ShiftInvariant.steps_cycle_take cycle calm (by decide) (by circuit_decide) n,
    lit_shift, Level.overflow_shift]
  refine ⟨rfl, ?_⟩
  have hn : n % 220 < 220 := Nat.mod_lt _ (by decide)
  generalize n % 220 = i at hn
  interval_cases i
  · exact (congrArg Level.overflow state_run_1).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_2).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_3).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_4).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_5).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_6).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_7).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_8).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_9).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_10).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_11).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_12).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_13).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_14).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_15).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_16).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_17).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_18).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_19).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_20).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_21).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_22).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_23).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_24).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_25).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_26).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_27).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_28).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_29).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_30).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_31).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_32).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_33).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_34).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_35).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_36).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_37).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_38).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_39).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_40).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_41).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_42).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_43).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_44).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_45).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_46).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_47).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_48).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_49).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_50).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_51).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_52).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_53).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_54).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_55).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_56).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_57).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_58).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_59).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_60).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_61).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_62).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_63).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_64).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_65).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_66).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_67).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_68).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_69).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_70).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_71).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_72).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_73).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_74).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_75).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_76).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_77).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_78).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_79).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_80).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_81).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_82).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_83).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_84).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_85).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_86).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_87).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_88).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_89).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_90).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_91).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_92).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_93).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_94).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_95).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_96).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_97).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_98).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_99).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_100).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_101).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_102).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_103).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_104).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_105).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_106).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_107).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_108).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_109).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_110).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_111).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_112).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_113).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_114).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_115).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_116).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_117).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_118).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_119).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_120).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_121).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_122).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_123).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_124).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_125).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_126).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_127).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_128).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_129).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_130).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_131).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_132).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_133).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_134).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_135).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_136).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_137).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_138).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_139).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_140).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_141).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_142).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_143).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_144).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_145).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_146).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_147).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_148).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_149).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_150).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_151).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_152).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_153).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_154).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_155).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_156).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_157).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_158).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_159).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_160).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_161).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_162).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_163).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_164).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_165).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_166).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_167).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_168).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_169).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_170).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_171).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_172).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_173).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_174).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_175).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_176).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_177).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_178).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_179).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_180).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_181).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_182).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_183).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_184).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_185).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_186).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_187).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_188).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_189).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_190).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_191).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_192).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_193).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_194).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_195).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_196).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_197).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_198).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_199).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_200).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_201).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_202).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_203).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_204).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_205).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_206).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_207).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_208).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_209).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_210).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_211).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_212).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_213).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_214).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_215).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_216).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_217).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_218).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_219).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_220).trans (by circuit_decide)

assert_standard_axioms runs_for_ever

end Redstone.Theorems.Clock.ForeverTorchBurnout

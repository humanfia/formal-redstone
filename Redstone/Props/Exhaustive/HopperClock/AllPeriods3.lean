import Redstone.Props.Exhaustive.HopperClock.Periods3.P0000
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0012
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0024
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0036
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0048
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0060
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0072
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0084
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0096
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0108
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0120
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0132
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0144
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0156
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0168
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0180
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0192
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0204
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0216
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0228
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0240
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0252
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0264
import Redstone.Props.Exhaustive.HopperClock.Periods3.P0276

/-! Etho's hopper clock with 3 items: every period `j < 280`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The number of periods checked with 3 items. -/
def checked3 : ℕ := 280

/-- Every period `j < 280` of the clock with 3 items. -/
theorem all_periods_3 (j : ℕ) (hhi : j < checked3) : Period clock3 j := by
  change j < 280 at hhi
  rcases Nat.lt_or_ge j 12 with h | h
  · exact periods_3_0 j (Nat.zero_le j) h
  have hlo : 12 ≤ j := h
  rcases Nat.lt_or_ge j 24 with h | h
  · exact periods_3_12 j hlo h
  have hlo : 24 ≤ j := h
  rcases Nat.lt_or_ge j 36 with h | h
  · exact periods_3_24 j hlo h
  have hlo : 36 ≤ j := h
  rcases Nat.lt_or_ge j 48 with h | h
  · exact periods_3_36 j hlo h
  have hlo : 48 ≤ j := h
  rcases Nat.lt_or_ge j 60 with h | h
  · exact periods_3_48 j hlo h
  have hlo : 60 ≤ j := h
  rcases Nat.lt_or_ge j 72 with h | h
  · exact periods_3_60 j hlo h
  have hlo : 72 ≤ j := h
  rcases Nat.lt_or_ge j 84 with h | h
  · exact periods_3_72 j hlo h
  have hlo : 84 ≤ j := h
  rcases Nat.lt_or_ge j 96 with h | h
  · exact periods_3_84 j hlo h
  have hlo : 96 ≤ j := h
  rcases Nat.lt_or_ge j 108 with h | h
  · exact periods_3_96 j hlo h
  have hlo : 108 ≤ j := h
  rcases Nat.lt_or_ge j 120 with h | h
  · exact periods_3_108 j hlo h
  have hlo : 120 ≤ j := h
  rcases Nat.lt_or_ge j 132 with h | h
  · exact periods_3_120 j hlo h
  have hlo : 132 ≤ j := h
  rcases Nat.lt_or_ge j 144 with h | h
  · exact periods_3_132 j hlo h
  have hlo : 144 ≤ j := h
  rcases Nat.lt_or_ge j 156 with h | h
  · exact periods_3_144 j hlo h
  have hlo : 156 ≤ j := h
  rcases Nat.lt_or_ge j 168 with h | h
  · exact periods_3_156 j hlo h
  have hlo : 168 ≤ j := h
  rcases Nat.lt_or_ge j 180 with h | h
  · exact periods_3_168 j hlo h
  have hlo : 180 ≤ j := h
  rcases Nat.lt_or_ge j 192 with h | h
  · exact periods_3_180 j hlo h
  have hlo : 192 ≤ j := h
  rcases Nat.lt_or_ge j 204 with h | h
  · exact periods_3_192 j hlo h
  have hlo : 204 ≤ j := h
  rcases Nat.lt_or_ge j 216 with h | h
  · exact periods_3_204 j hlo h
  have hlo : 216 ≤ j := h
  rcases Nat.lt_or_ge j 228 with h | h
  · exact periods_3_216 j hlo h
  have hlo : 228 ≤ j := h
  rcases Nat.lt_or_ge j 240 with h | h
  · exact periods_3_228 j hlo h
  have hlo : 240 ≤ j := h
  rcases Nat.lt_or_ge j 252 with h | h
  · exact periods_3_240 j hlo h
  have hlo : 252 ≤ j := h
  rcases Nat.lt_or_ge j 264 with h | h
  · exact periods_3_252 j hlo h
  have hlo : 264 ≤ j := h
  rcases Nat.lt_or_ge j 276 with h | h
  · exact periods_3_264 j hlo h
  have hlo : 276 ≤ j := h
  exact periods_3_276 j hlo hhi

assert_standard_axioms all_periods_3

end Redstone.Exhaustive.HopperClock

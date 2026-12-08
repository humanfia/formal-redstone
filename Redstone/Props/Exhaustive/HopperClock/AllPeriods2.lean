import Redstone.Props.Exhaustive.HopperClock.Periods2.P0000
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0020
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0040
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0060
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0080
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0100
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0120
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0140
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0160
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0180
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0200
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0220
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0240
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0260
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0280
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0300
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0320
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0340
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0360
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0380
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0400
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0420
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0440
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0460
import Redstone.Props.Exhaustive.HopperClock.Periods2.P0480

/-! Etho's hopper clock with 2 items: every period `j < 500`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The number of periods checked with 2 items. -/
def checked2 : ℕ := 500

/-- Every period `j < 500` of the clock with 2 items. -/
theorem all_periods_2 (j : ℕ) (hhi : j < checked2) : Period clock2 j := by
  change j < 500 at hhi
  rcases Nat.lt_or_ge j 20 with h | h
  · exact periods_2_0 j (Nat.zero_le j) h
  have hlo : 20 ≤ j := h
  rcases Nat.lt_or_ge j 40 with h | h
  · exact periods_2_20 j hlo h
  have hlo : 40 ≤ j := h
  rcases Nat.lt_or_ge j 60 with h | h
  · exact periods_2_40 j hlo h
  have hlo : 60 ≤ j := h
  rcases Nat.lt_or_ge j 80 with h | h
  · exact periods_2_60 j hlo h
  have hlo : 80 ≤ j := h
  rcases Nat.lt_or_ge j 100 with h | h
  · exact periods_2_80 j hlo h
  have hlo : 100 ≤ j := h
  rcases Nat.lt_or_ge j 120 with h | h
  · exact periods_2_100 j hlo h
  have hlo : 120 ≤ j := h
  rcases Nat.lt_or_ge j 140 with h | h
  · exact periods_2_120 j hlo h
  have hlo : 140 ≤ j := h
  rcases Nat.lt_or_ge j 160 with h | h
  · exact periods_2_140 j hlo h
  have hlo : 160 ≤ j := h
  rcases Nat.lt_or_ge j 180 with h | h
  · exact periods_2_160 j hlo h
  have hlo : 180 ≤ j := h
  rcases Nat.lt_or_ge j 200 with h | h
  · exact periods_2_180 j hlo h
  have hlo : 200 ≤ j := h
  rcases Nat.lt_or_ge j 220 with h | h
  · exact periods_2_200 j hlo h
  have hlo : 220 ≤ j := h
  rcases Nat.lt_or_ge j 240 with h | h
  · exact periods_2_220 j hlo h
  have hlo : 240 ≤ j := h
  rcases Nat.lt_or_ge j 260 with h | h
  · exact periods_2_240 j hlo h
  have hlo : 260 ≤ j := h
  rcases Nat.lt_or_ge j 280 with h | h
  · exact periods_2_260 j hlo h
  have hlo : 280 ≤ j := h
  rcases Nat.lt_or_ge j 300 with h | h
  · exact periods_2_280 j hlo h
  have hlo : 300 ≤ j := h
  rcases Nat.lt_or_ge j 320 with h | h
  · exact periods_2_300 j hlo h
  have hlo : 320 ≤ j := h
  rcases Nat.lt_or_ge j 340 with h | h
  · exact periods_2_320 j hlo h
  have hlo : 340 ≤ j := h
  rcases Nat.lt_or_ge j 360 with h | h
  · exact periods_2_340 j hlo h
  have hlo : 360 ≤ j := h
  rcases Nat.lt_or_ge j 380 with h | h
  · exact periods_2_360 j hlo h
  have hlo : 380 ≤ j := h
  rcases Nat.lt_or_ge j 400 with h | h
  · exact periods_2_380 j hlo h
  have hlo : 400 ≤ j := h
  rcases Nat.lt_or_ge j 420 with h | h
  · exact periods_2_400 j hlo h
  have hlo : 420 ≤ j := h
  rcases Nat.lt_or_ge j 440 with h | h
  · exact periods_2_420 j hlo h
  have hlo : 440 ≤ j := h
  rcases Nat.lt_or_ge j 460 with h | h
  · exact periods_2_440 j hlo h
  have hlo : 460 ≤ j := h
  rcases Nat.lt_or_ge j 480 with h | h
  · exact periods_2_460 j hlo h
  have hlo : 480 ≤ j := h
  exact periods_2_480 j hlo hhi

assert_standard_axioms all_periods_2

end Redstone.Exhaustive.HopperClock

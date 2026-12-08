import Redstone.Props.Exhaustive.HopperClock.Periods1.P0000
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0030
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0060
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0090
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0120
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0150
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0180
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0210
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0240
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0270
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0300
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0330
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0360
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0390
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0420
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0450
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0480
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0510
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0540
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0570
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0600
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0630
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0660
import Redstone.Props.Exhaustive.HopperClock.Periods1.P0690

/-! Etho's hopper clock with 1 item: every period `j < 720`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The number of periods checked with 1 item. -/
def checked1 : ℕ := 720

/-- Every period `j < 720` of the clock with 1 item. -/
theorem all_periods_1 (j : ℕ) (hhi : j < checked1) : Period clock1 j := by
  change j < 720 at hhi
  rcases Nat.lt_or_ge j 30 with h | h
  · exact periods_1_0 j (Nat.zero_le j) h
  have hlo : 30 ≤ j := h
  rcases Nat.lt_or_ge j 60 with h | h
  · exact periods_1_30 j hlo h
  have hlo : 60 ≤ j := h
  rcases Nat.lt_or_ge j 90 with h | h
  · exact periods_1_60 j hlo h
  have hlo : 90 ≤ j := h
  rcases Nat.lt_or_ge j 120 with h | h
  · exact periods_1_90 j hlo h
  have hlo : 120 ≤ j := h
  rcases Nat.lt_or_ge j 150 with h | h
  · exact periods_1_120 j hlo h
  have hlo : 150 ≤ j := h
  rcases Nat.lt_or_ge j 180 with h | h
  · exact periods_1_150 j hlo h
  have hlo : 180 ≤ j := h
  rcases Nat.lt_or_ge j 210 with h | h
  · exact periods_1_180 j hlo h
  have hlo : 210 ≤ j := h
  rcases Nat.lt_or_ge j 240 with h | h
  · exact periods_1_210 j hlo h
  have hlo : 240 ≤ j := h
  rcases Nat.lt_or_ge j 270 with h | h
  · exact periods_1_240 j hlo h
  have hlo : 270 ≤ j := h
  rcases Nat.lt_or_ge j 300 with h | h
  · exact periods_1_270 j hlo h
  have hlo : 300 ≤ j := h
  rcases Nat.lt_or_ge j 330 with h | h
  · exact periods_1_300 j hlo h
  have hlo : 330 ≤ j := h
  rcases Nat.lt_or_ge j 360 with h | h
  · exact periods_1_330 j hlo h
  have hlo : 360 ≤ j := h
  rcases Nat.lt_or_ge j 390 with h | h
  · exact periods_1_360 j hlo h
  have hlo : 390 ≤ j := h
  rcases Nat.lt_or_ge j 420 with h | h
  · exact periods_1_390 j hlo h
  have hlo : 420 ≤ j := h
  rcases Nat.lt_or_ge j 450 with h | h
  · exact periods_1_420 j hlo h
  have hlo : 450 ≤ j := h
  rcases Nat.lt_or_ge j 480 with h | h
  · exact periods_1_450 j hlo h
  have hlo : 480 ≤ j := h
  rcases Nat.lt_or_ge j 510 with h | h
  · exact periods_1_480 j hlo h
  have hlo : 510 ≤ j := h
  rcases Nat.lt_or_ge j 540 with h | h
  · exact periods_1_510 j hlo h
  have hlo : 540 ≤ j := h
  rcases Nat.lt_or_ge j 570 with h | h
  · exact periods_1_540 j hlo h
  have hlo : 570 ≤ j := h
  rcases Nat.lt_or_ge j 600 with h | h
  · exact periods_1_570 j hlo h
  have hlo : 600 ≤ j := h
  rcases Nat.lt_or_ge j 630 with h | h
  · exact periods_1_600 j hlo h
  have hlo : 630 ≤ j := h
  rcases Nat.lt_or_ge j 660 with h | h
  · exact periods_1_630 j hlo h
  have hlo : 660 ≤ j := h
  rcases Nat.lt_or_ge j 690 with h | h
  · exact periods_1_660 j hlo h
  have hlo : 690 ≤ j := h
  exact periods_1_690 j hlo hhi

assert_standard_axioms all_periods_1

end Redstone.Exhaustive.HopperClock

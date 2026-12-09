import RedstoneProps.Spec.SemiSeamless3x3

/-!
# The real game

`vanilla` is the interpretation of unmodified Java Edition 26.3 that the record statements are
about. It is not constructed: it stands on `sorryAx`.
-/

namespace Redstone.Spec.SemiSeamless3x3

/-- The interpretation of unmodified Java Edition 26.3 that the record statements are about:
the states, legal choices, survival steps, enclosure, projection and game tick of the real game,
as the docstring of `Java26_3` describes them. **Not constructed yet.** It is a placeholder
that stands on `sorryAx`: Lean knows nothing about it, so before it is defined only what holds
in every interpretation can be proved about it, and every declaration that mentions it depends
on `sorryAx`. The executable model of this repository covers a part of the game only. -/
noncomputable def vanilla : Java26_3 := sorry

end Redstone.Spec.SemiSeamless3x3

import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `1992 ≤ j < 2016` (`pulses_1992`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 1992 pulses. -/
def start_1992 : Level := canon 1992

checkpoints pulse1992 := schedule from start_1992

theorem pulse_1992 : Pulse 1992 :=
  pulse_of_run pulse1992_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1993 pulses. -/
def start_1993 : Level := canon 1993

checkpoints pulse1993 := schedule from start_1993

theorem pulse_1993 : Pulse 1993 :=
  pulse_of_run pulse1993_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1994 pulses. -/
def start_1994 : Level := canon 1994

checkpoints pulse1994 := schedule from start_1994

theorem pulse_1994 : Pulse 1994 :=
  pulse_of_run pulse1994_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1995 pulses. -/
def start_1995 : Level := canon 1995

checkpoints pulse1995 := schedule from start_1995

theorem pulse_1995 : Pulse 1995 :=
  pulse_of_run pulse1995_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1996 pulses. -/
def start_1996 : Level := canon 1996

checkpoints pulse1996 := schedule from start_1996

theorem pulse_1996 : Pulse 1996 :=
  pulse_of_run pulse1996_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1997 pulses. -/
def start_1997 : Level := canon 1997

checkpoints pulse1997 := schedule from start_1997

theorem pulse_1997 : Pulse 1997 :=
  pulse_of_run pulse1997_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1998 pulses. -/
def start_1998 : Level := canon 1998

checkpoints pulse1998 := schedule from start_1998

theorem pulse_1998 : Pulse 1998 :=
  pulse_of_run pulse1998_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1999 pulses. -/
def start_1999 : Level := canon 1999

checkpoints pulse1999 := schedule from start_1999

theorem pulse_1999 : Pulse 1999 :=
  pulse_of_run pulse1999_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2000 pulses. -/
def start_2000 : Level := canon 2000

checkpoints pulse2000 := schedule from start_2000

theorem pulse_2000 : Pulse 2000 :=
  pulse_of_run pulse2000_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2001 pulses. -/
def start_2001 : Level := canon 2001

checkpoints pulse2001 := schedule from start_2001

theorem pulse_2001 : Pulse 2001 :=
  pulse_of_run pulse2001_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2002 pulses. -/
def start_2002 : Level := canon 2002

checkpoints pulse2002 := schedule from start_2002

theorem pulse_2002 : Pulse 2002 :=
  pulse_of_run pulse2002_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2003 pulses. -/
def start_2003 : Level := canon 2003

checkpoints pulse2003 := schedule from start_2003

theorem pulse_2003 : Pulse 2003 :=
  pulse_of_run pulse2003_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2004 pulses. -/
def start_2004 : Level := canon 2004

checkpoints pulse2004 := schedule from start_2004

theorem pulse_2004 : Pulse 2004 :=
  pulse_of_run pulse2004_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2005 pulses. -/
def start_2005 : Level := canon 2005

checkpoints pulse2005 := schedule from start_2005

theorem pulse_2005 : Pulse 2005 :=
  pulse_of_run pulse2005_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2006 pulses. -/
def start_2006 : Level := canon 2006

checkpoints pulse2006 := schedule from start_2006

theorem pulse_2006 : Pulse 2006 :=
  pulse_of_run pulse2006_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2007 pulses. -/
def start_2007 : Level := canon 2007

checkpoints pulse2007 := schedule from start_2007

theorem pulse_2007 : Pulse 2007 :=
  pulse_of_run pulse2007_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2008 pulses. -/
def start_2008 : Level := canon 2008

checkpoints pulse2008 := schedule from start_2008

theorem pulse_2008 : Pulse 2008 :=
  pulse_of_run pulse2008_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2009 pulses. -/
def start_2009 : Level := canon 2009

checkpoints pulse2009 := schedule from start_2009

theorem pulse_2009 : Pulse 2009 :=
  pulse_of_run pulse2009_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2010 pulses. -/
def start_2010 : Level := canon 2010

checkpoints pulse2010 := schedule from start_2010

theorem pulse_2010 : Pulse 2010 :=
  pulse_of_run pulse2010_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2011 pulses. -/
def start_2011 : Level := canon 2011

checkpoints pulse2011 := schedule from start_2011

theorem pulse_2011 : Pulse 2011 :=
  pulse_of_run pulse2011_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2012 pulses. -/
def start_2012 : Level := canon 2012

checkpoints pulse2012 := schedule from start_2012

theorem pulse_2012 : Pulse 2012 :=
  pulse_of_run pulse2012_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2013 pulses. -/
def start_2013 : Level := canon 2013

checkpoints pulse2013 := schedule from start_2013

theorem pulse_2013 : Pulse 2013 :=
  pulse_of_run pulse2013_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2014 pulses. -/
def start_2014 : Level := canon 2014

checkpoints pulse2014 := schedule from start_2014

theorem pulse_2014 : Pulse 2014 :=
  pulse_of_run pulse2014_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2015 pulses. -/
def start_2015 : Level := canon 2015

checkpoints pulse2015 := schedule from start_2015

theorem pulse_2015 : Pulse 2015 :=
  pulse_of_run pulse2015_run (by circuit_decide) (by circuit_decide)

theorem pulses_1992 (j : ℕ) (h1 : 1992 ≤ j) (h2 : j < 2016) : Pulse j := by
  interval_cases j
  exacts [
    pulse_1992, pulse_1993, pulse_1994, pulse_1995, pulse_1996, pulse_1997, pulse_1998, pulse_1999,
    pulse_2000, pulse_2001, pulse_2002, pulse_2003, pulse_2004, pulse_2005, pulse_2006, pulse_2007,
    pulse_2008, pulse_2009, pulse_2010, pulse_2011, pulse_2012, pulse_2013, pulse_2014, pulse_2015]

assert_standard_axioms pulses_1992

end Redstone.Exhaustive.DropperTFF

#!/usr/bin/env python3
"""Runs a command with transparent huge pages switched off for it and for every process it
starts (Linux, `prctl(PR_SET_THP_DISABLE)`, which fork and exec keep):

    python3 tools/exhaustive/nothp.py lake build RedstoneExhaustive

Why: Redstone/Props/Proof/README.md, "Exhaustive theorems". With 28 files checked at once on one
machine, two thirds of the processor time went to the operating system without this, and a
tenth with it.
"""
import ctypes
import os
import sys

PR_SET_THP_DISABLE = 41

if len(sys.argv) < 2:
    sys.exit("usage: nothp.py <command> [arguments...]")
libc = ctypes.CDLL(None, use_errno=True)
if libc.prctl(PR_SET_THP_DISABLE, 1, 0, 0, 0) != 0:
    print(f"nothp.py: prctl failed (errno {ctypes.get_errno()}); running the command as it is",
          file=sys.stderr)
os.execvp(sys.argv[1], sys.argv[1:])

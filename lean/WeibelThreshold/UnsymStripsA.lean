-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymStripsA.lean - relativistic beams with unsymmetric drifts: the finite check on some strips of the drift, evaluated by the kernel
-/
-- version 1.1, December 2026
module

public import WeibelThreshold.UnsymCheck

@[expose] public section

namespace WeibelThreshold

theorem strip_30_40 : boxCheck (30 / 100) (40 / 100) (9165 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_40_50 : boxCheck (40 / 100) (50 / 100) (8660 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_50_60 : boxCheck (50 / 100) (60 / 100) (8000 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_60_65 : boxCheck (60 / 100) (65 / 100) (7599 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_65_70 : boxCheck (65 / 100) (70 / 100) (7141 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_70_72 : boxCheck (70 / 100) (72 / 100) (6939 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_72_74 : boxCheck (72 / 100) (74 / 100) (6726 / 10000) 24 0 1 0 40 = true := by decide +kernel

end WeibelThreshold

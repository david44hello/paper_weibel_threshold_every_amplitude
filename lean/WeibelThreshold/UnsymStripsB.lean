-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymStripsB.lean - relativistic beams with unsymmetric drifts: the finite check on some strips of the drift, evaluated by the kernel
-/
-- version 1.1, December 2026
module

public import WeibelThreshold.UnsymCheck

@[expose] public section

namespace WeibelThreshold

theorem strip_74_76 : boxCheck (74 / 100) (76 / 100) (6499 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_76_78 : boxCheck (76 / 100) (78 / 100) (6257 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_78_80 : boxCheck (78 / 100) (80 / 100) (6000 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_80_82 : boxCheck (80 / 100) (82 / 100) (5723 / 10000) 24 0 1 0 40 = true := by decide +kernel

end WeibelThreshold

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymStripsC.lean - relativistic beams with unsymmetric drifts: the finite check on some strips of the drift, evaluated by the kernel
-/
-- version 1.1, December 2026
module

public import WeibelThreshold.UnsymCheck

@[expose] public section

namespace WeibelThreshold

theorem strip_82_84 : boxCheck (82 / 100) (84 / 100) (5425 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_84_86 : boxCheck (84 / 100) (86 / 100) (5102 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_86_88 : boxCheck (86 / 100) (88 / 100) (4749 / 10000) 24 0 1 0 40 = true := by decide +kernel

end WeibelThreshold

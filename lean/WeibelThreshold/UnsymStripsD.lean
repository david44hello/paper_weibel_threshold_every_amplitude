-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymStripsD.lean - relativistic beams with unsymmetric drifts: the finite check on some strips of the drift, evaluated by the kernel
-/
-- version 1.1, December 2026
module

public import WeibelThreshold.UnsymCheck

@[expose] public section

namespace WeibelThreshold

theorem strip_88_89 : boxCheck (88 / 100) (89 / 100) (4559 / 10000) 24 0 1 0 40 = true := by decide +kernel

theorem strip_89_90 : boxCheck (89 / 100) (90 / 100) (4358 / 10000) 24 0 1 0 40 = true := by decide +kernel

end WeibelThreshold

# Kernel axiom audit

Lean reported dependencies for 49 distinct declarations in 49 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `WeibelThreshold.Paper.beams_mean_square` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.bound_optimal` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.bound_optimal_exists` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.cold_beams_mean_square` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.energy_law_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.energy_law_2` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.entropy_law_1` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.entropy_law_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.every_wavelength_1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.every_wavelength_2` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.every_wavelength_condition` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.every_wavelength_sharp_1` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.every_wavelength_sharp_2` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.every_wavelength_two_beams` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.field_persists_1` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.integrable_exp_neg_coldness` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.kappaNR_growth` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.kappaNR_small` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.kappaStar_attained` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.kappaStar_eq` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.linear_stable_nonrelativistic` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.linear_stable_relativistic` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.linear_threshold_2` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.linear_threshold_nonrelativistic` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.linear_threshold_relativistic` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.numerator_le` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.numerator_undisturbed` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.pinch_two_beams` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.pinched_field_persists` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.seed_coldness` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.seed_coldness_eq` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.seed_kappa_finite` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.seed_log_deriv` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.seed_ratio_le` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.solution_1_exists` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.solution_2_exists` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.three_halves_optimal` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.threshold_1_nonrelativistic` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.threshold_1_relativistic` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.threshold_1_seed` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.threshold_2_nonrelativistic` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.threshold_2_relativistic` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.threshold_2_seed` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.threshold_2_unsymmetric` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.threshold_cold` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.threshold_every_g` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.torus_inequality` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.torus_sharp` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `WeibelThreshold.Paper.torus_sharp_optimal` | 45 | `Classical.choice`, `Quot.sound`, `propext` |

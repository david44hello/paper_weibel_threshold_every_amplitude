# Interval-arithmetic programs

**Author:** Dave Goel. Version 1.00, December 2026.

Two steps in the proofs of the paper "Weibel Instability Threshold Proven Exact at Every Amplitude for Equal-Temperature Plasma Beams" (version 3) are proved by a computer with interval arithmetic. These are the programs. In interval arithmetic every number is replaced by an interval that contains it, and every operation rounds outwards. So an inequality that the program confirms on an interval holds at every point of it.

| Program | What it proves | Used in |
|---|---|---|
| `unsymmetric_beams_verify.py` | the inequality in Step 4 of the proof of Theorem 14(b), for all temperatures, all field strengths and all drift speeds up to 0.9 c | Appendix C |
| `barrier_intervals.py` | the numerical constants in the proof that the barrier of the example with two cold beams is at least 4.2e-4 T at the magnetic energy 7e-4 T | Appendix D.7 |

## How to run them

You need Python 3, [NumPy](https://numpy.org) for the first program and [mpmath](https://mpmath.org) for the second one.

```bash
python3 unsymmetric_beams_verify.py all
python3 barrier_intervals.py
```

| Program | Time on one processor core | Last line of a successful run |
|---|---|---|
| `unsymmetric_beams_verify.py` | about 2 seconds | `proved: the inequality on all three regions, 61353 boxes` |
| `barrier_intervals.py` | about 25 seconds | `F_*(7e-4 T) >= 4.2e-4 T  (1 piece)` |

If a step cannot be proved, the program stops with an error and does not print this line. The two `.log` files are the output of one complete run, with the versions of Python, NumPy and mpmath.

## How they work

**`unsymmetric_beams_verify.py`** divides the range of the three variables into boxes. On each box it computes a lower bound for the difference of the two sides. If the bound is positive, the box is done. If not, the box is cut in half. The proof is complete when no box is left. The limits of very small and very large temperatures and fields are ends of finite boxes, so nothing is left out. The program uses only addition, subtraction, multiplication, division and the square root, which the IEEE standard rounds correctly, and it moves the ends of each result outwards by one floating-point number. The text at the top of the file states the inequality and gives the reason for each step.

**`barrier_intervals.py`** checks each constant of the proof on small pieces of its range. It uses the interval type of mpmath for the basic operations and the square root. The exponential function is computed in the program itself, with a bound for the remainder of its series.

The first program was also compared with exact fractions and with calculations in 50 digits. That test is not part of this folder and not part of the proof.

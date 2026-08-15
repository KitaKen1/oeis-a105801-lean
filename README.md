# A Lean proof of OEIS A105801

This repository proves the exact `research open` target for
[OEIS A105801](https://oeis.org/A105801) registered in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/105801.lean).

The Fibonacci–Collatz sequence starts with `a(1) = 1`, `a(2) = 2` and uses

```text
a(n+2) = (a(n) + a(n+1)) / 2       if the sum is even,
a(n+2) = 3(a(n) + a(n+1)) + 1      if the sum is odd.
```

The theorem says that for every `k > 0`, the sequence is eventually constant modulo `3^k`.

## Formal Conjectures target

The file in `lean/` imports the current Formal Conjectures definition and proves a theorem
with exactly the registered type:

```lean
theorem conjecture_solved :
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, ∀ n : ℕ, m < n →
      OeisA105801.a n ≡ OeisA105801.a (m + 1) [MOD (3 ^ k)]
```

Thus `OeisA105801.conjecture` can be changed from `research open` to `research solved`.
At the pinned upstream commit it is still marked `research open` and its body is `by sorry`.

## Mathematical explanation (AI generated)

Set

```text
y(n) = 5a(n) + 1.
```

For a consecutive pair `(u,v) = (y(n),y(n+1))`, the recurrence becomes

```text
H(u,v) = (v,(u+v)/2)      when u+v is even,
T(u,v) = (v,3(u+v))       when u+v is odd.
```

The proof uses four observations.

1. If `u` and `v` have the same parity and are unequal, an `H` step halves the positive gap
   `|u-v|`. Therefore an `H`-only run is finite and eventually reaches mixed parity.
2. From any positive unequal pair, the parity branches eventually reach an odd-even pair.
3. Starting at an odd-even pair, two consecutive `T` steps give

   ```text
   T²(u,v) = 3 · (u+v, 3u+4v).
   ```

   The normalized pair on the right is again positive and unequal.
4. Multiplication by an odd number commutes with both branches. Hence the same argument can be
   repeated after factoring out `3^r`, producing a state divisible by `3^(r+1)`.

Starting from

```text
(y(1),y(2)) = (6,11),
```

induction gives a consecutive pair divisible by `3^k` for every `k`. Once attained, this common
factor is preserved by all later steps. Consequently

```text
3^k ∣ 5a(n) + 1
```

for every sufficiently large `n`. Since `5` is coprime to `3^k`, all those terms have the same
residue modulo `3^k` (namely `-5⁻¹`). This is exactly the Formal Conjectures statement.

## Files

| Directory | Lean version | Purpose |
|---|---:|---|
| `lean/` | `v4.27.0` | Imports Formal Conjectures pinned to commit `2411d22e...` and proves the exact target |
| `lean4web/` | `v4.27.0` | Standalone mathlib-only proof; reproduces the registered sequence definition |

Each directory contains one proof file, `lakefile.toml`, `lean-toolchain`, and the generated
`lake-manifest.json`.

The standalone file can also be copied directly into [Lean4Web](https://live.lean-lang.org/):

```text
lean4web/OeisA105801Lean4Web.lean
```

## Verification

Formal Conjectures version:

```bash
cd lean
lake update
lake exe cache get
lake --wfail build
```

Standalone mathlib/Lean4Web version:

```bash
cd lean4web
lake update
lake exe cache get
lake --wfail build
```

Both proof files are kernel checked and contain no `sorry`, `admit`, custom axiom,
`native_decide`, or `unsafe` theorem. Their final `#print axioms` commands report only Lean's
standard axioms:

```text
[propext, Classical.choice, Quot.sound]
```

## Status boundary

What is proved here:

```text
For every k > 0, the A105801 sequence is eventually constant modulo 3^k.
```

The internal pumping theorem works for arbitrary positive unequal transformed pairs. The related
A181717 initial condition is therefore covered mathematically by the same argument, but this
repository formalizes only the current A105801 target registered in Formal Conjectures.

## Sources

- [OEIS A105801](https://oeis.org/A105801)
- [Formal Conjectures: `OEIS/105801.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/105801.lean)

## AI usage disclosure

This formalization was assisted by ChatGPT 5.6 sol and Codex GPT 5.6 sol with xhigh reasoning.

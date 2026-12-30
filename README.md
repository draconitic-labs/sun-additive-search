# An isolated offset in four additive problems

Fix **any** bound $B\ge26$. As $X$ grows, about $X/(2\log X)$ primes $p\le X$ have the following property. At $n=p+26$, **26 is the only working offset up to $B$ in each of four problems of Zhi-Wei Sun**. The same count applies to integers $n\le X+26$, since the first problem forces $n-26$ to be prime.

[The Lean theorem](Isolated/Rate.lean) is asymptotic. The [searches below](#finite-searches) address a separate existence question on finite ranges. All four unrestricted existence questions remain open here.

## What counts as a working offset?

All variables in the table are nonnegative integers. The offset $d$ must give the specified remainder.

| Problem | Offset $d$ | Remainder $n-d$ | How to get 26 for odd $n$ |
|---|---|---|---|
| [A304081](https://oeis.org/A304081) | squarefree $2^k+(1+n\bmod 2)5^m$ | odd prime | $2^4+2\cdot5$ |
| [A303656](https://oeis.org/A303656) | $3^a+5^b$ | sum of two squares | $3^0+5^2$ |
| [A308734](https://oeis.org/A308734) | $(2^a3^b)^2+(2^c5^e)^2$ | sum of two squares | $1^2+5^2$ |
| [A281976](https://oeis.org/A281976) | $u^2+v^2$ with $u$ and $u+24v$ squares | sum of two squares | $u=1,v=5$ gives $u+24v=121$ |

The [definitions](Isolated/Cases.lean) count distinct offsets. Several choices of exponents or of a pair of squares producing the same offset count once.

## Why one half?

The main step, `Isolated.typical`, says that for a fixed $B$, almost every prime $p$ has **no other prime or sum of two squares** in $[p-B,p+B]$. For such $p$, any working offset $d\le B$ at $p+26$ must be 26. For $d=26$ to work in all four problems it is necessary and sufficient that $p\equiv1\bmod4$, by the two-square theorem and the first row’s odd-prime condition. The prime number theorem in arithmetic progressions gives the factor $1/2$.

Here is the argument for isolation. Fix a nonzero shift $h$ with $|h|\le B$. Choose a finite set of primes $q\equiv3\bmod4$ above $T>B$. Count the hits $q\mid p+h$ by $H$ and the repeated hits $q^2\mid p+h$ by $J$. Put $W=\sum_q1/(q-1)$.

1. On primes, the limiting frequency of a hit at $q$ is $1/(q-1)$. Two distinct hits have the product frequency by the Chinese remainder theorem. A repeated hit has frequency $1/(q(q-1))$.
2. The limiting means of $(H-W)^2$ and $J$ are therefore at most $W$ and $W/T$.
3. If $p+h$ is prime or a sum of two squares, then $H\le J+1$. Each hit on a sum of two squares must be repeated. A prime can introduce at most one exception.
4. For the indicator $I$ of that event this gives $W^2 I\le(H-W)^2+2W(J+1)$. The upper limiting proportion is at most $3/W+2/T$. We may first choose $T$ large and then $W$ arbitrarily large by divergence of the reciprocal sum in this progression.

There are finitely many shifts. The Lean files use $n+t=p+s$ with $s,t\le B$ to include shifts of either sign. The normalization is $\log(X)/X$ times a sum over primes through $X$.

| Source | Contents |
|---|---|
| [Pattern](Isolated/Pattern.lean) and [Cases](Isolated/Cases.lean) | A separate congruence construction giving arbitrarily large examples via Dirichlet’s theorem |
| [Primes](Isolated/Primes.lean) | Divergence above any fixed threshold |
| [Means](Isolated/Means.lean) | Prime averages of the hit indicators |
| [Variance](Isolated/Variance.lean) and [Rare](Isolated/Rare.lean) | Second moment and the one-shift bound |
| [Rate](Isolated/Rate.lean) | Isolation and the exact asymptotic for the common offset |

With Lean 4.36.0 and the pinned Mathlib dependency, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

All eleven [axiom checks](Audit.lean) report only `propext`, `Classical.choice` and `Quot.sound`.

## Finite searches

The checked ranges are inclusive. These are exhaustive computations using integer arithmetic. The Lean result above does not rely on them.

| Problem | Range | Target $n$ | First working offset | Rank | Remainder |
|---|---|---:|---:|---:|---|
| A304081, even | $8$ to $2\cdot10^{12}$ | 954843713892 | 152587894721 | 470 | 802255819171 |
| A304081, odd | $9$ to $2\cdot10^{12}-1$ | 659352273429 | 305184169858 | 478 | 354168103571 |
| A303656 | $2$ to $10^{12}$ | 805483638022 | 397186114 | 244 | $467442^2+765888^2$ |
| A308734 | $2$ to $10^{12}$ | 418609144399 | 976562509 | 4647 | $94833^2+639249^2$ |
| A281976 | $0$ to $10^{12}$ | 894269270456 | 332676 | 509 | $235706^2+915812^2$ |

Each row gives the deepest recorded first success for the indicated search. For instance, at 418609144399 the successful smooth coordinates are 3 and 31250. The other 4646 smaller offsets all fail. The record checks for the last three rows also cover the intermediate records, testing 38,538 earlier offsets by direct enumeration.

For related asymptotic results, [Bo He’s preprint on the strong 24-conjecture](https://arxiv.org/abs/2609.13338) reports a proof of A281976 for sufficiently large integers. [This preprint on even exponents](https://aixiv.online/abs/2612.00283) reports a positive proportion result for shifts of the form in A303656. Neither result is assumed here.

### How the checks work

[Prime search](prime/sum.cpp). Let $T$ consist of the distinct squarefree $2^a+5^b$ with $a\ge1$ and $b\ge0$. The offsets are $T$ for even $n$ and $2T$ for odd $n$. Indeed $k=0$ gives the wrong parity. In the odd case $k=1$ gives a multiple of four. Every member of $T$ is odd, so doubling preserves squarefreeness. A moving sieve marks composite positions and 1 on the index $(p-1)/2$. Each word tests 64 targets against an offset. After 144 offsets, or upon leaving the window, the program checks surviving targets individually, with trial division for distant remainders.

[Two-square search](squares/scan.cpp). The program generates 465, 13,762 and 851,400 distinct offsets through $10^{12}$ in the three respective rows. For A281976 write $u=t^2$ and $v=(w^2-t^2)/24$ with $w\ge t$. For positive remainders the sieve excludes odd parts congruent to 3 modulo 4 and odd valuations at primes congruent to 3 modulo 4 through the square root of the upper limit. At most one larger prime can divide a remainder, and if it were the only remaining obstruction then the odd part would be 3 modulo 4. Zero is allowed. Word intersections test the first 60 offsets, followed by individual tests for survivors.

Two exact reductions save work.

* In A308734, if $4\mid n$ and $n\ge8$, double the four coordinates of a solution at $n/4$. The two smooth coordinates stay in their required forms.
* In A281976, if $16\mid n$ and $n>0$, multiply all four coordinates of a solution at $n/16$ by four. Both square conditions persist.

The full run starts at zero. For a run starting at a higher lower limit these reductions presume coverage below it. The square search reports records among directly searched targets. A record is the position of the first successful **distinct** offset in increasing order, counting from one. Only targets reaching the individual checks can set a reported record.

### Reproduction

Use Bash, a C++20 compiler supporting the GCC builtins, Python 3.11 or later, and standard Unix tools. Leave assertions enabled. The numerical code runs independently of Lean.

```sh
bash run.sh small
bash run.sh records
bash run.sh full
```

* `small` runs direct checks on both sieves, including the prime window boundary, and pilot searches through $10^8$ and $1.5\cdot10^9$ respectively.
* `records` rechecks all saved records. [Trial division](prime/direct.py) starts both original exponents at zero. For the other three problems a [separate generator](squares/records.py) reconstructs the winning coordinates. A [two-pointer enumeration](squares/trace.cpp) excludes all earlier distinct offsets for those records without using the prime table.
* `full` runs both checks and the entire search. Allow several CPU hours. It compares every progress line with the stored logs after removing CPU times.

The [prime logs](data/q100) continue in [q1000](data/q1000) and [q2000](data/q2000). Each line after the range records a checkpoint with separate counts for even and odd targets, or the final coverage total. The columns show targets processed, individual checks, cases leaving the window, and the deepest offset rank with its first target. The [two-square log](data/trillion) lists A303656, A308734 and A281976 in that order. Its columns count targets, scaling reductions, individual checks, cases leaving the window, the deepest rank and the first target at that rank. Incremental records are recorded separately in the same file.

[Prime witnesses](data/prime-records) include the rank over the number of available offsets, the offset, the prime, all exponent pairs producing that offset, and the number of distinct successful offsets. [Two-square witnesses](data/square-records) give the problem number, target, offset, rank, generating parameters and remaining two coordinates.

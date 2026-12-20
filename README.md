# How often can a periodic selection take a prescribed share of an odd Pascal row?

For a fixed period, one can count the exceptional rows even when the selected residue classes change at every row. The bound below is uniform over the prescribed fraction, apart from three excluded fractions.

## 1. Counting exceptional rows

Fix a positive integer $q$ and a real $0<ρ<1$ with $ρ≠1/2$. For $m≥0$ write $n=2m+1$. A set $B$ of residue classes modulo $q$ selects all indices of row $n$ whose residue lies in $B$. Its weight is

$$
W_m(B)=\sum_{0≤j≤n,\ j\bmod q\in B}\binom{n}{j}.
$$

Put $k=\lfloor q/2\rfloor$, $r=q\bmod 2$, and $c=\lceil q/2\rceil$. The theorem `A397501Periodic.reflected_ratio_rows_card_le` gives

$$
\#\{m≥0:\exists B,\ W_m(B)=ρ\,2^{2m+1}\}
\le \big(2^r 3^k-2^k-1\big)(c-1).
$$

The quantified set of rows is exact. The statement bounds its size, without specifying its largest element. The fraction stays fixed while the set $B$ may vary with $m$. For example, $q=3$, $ρ=1/4$ and $B=\{0\}$ give weight $1+1=2$ in row 3. At fraction $1/2$ even indices give equality for every odd row when $q$ is even. The empty and full selections explain the exclusions of zero and one.

## 2. Quarter weights

The second theorem `A397501Periodic.reflected_quarter_rows_card_le` states the same bound for $4 W_m(B)=2^{2m+1}$ in natural-number arithmetic. Thus, outside a finite set of rows, every quarter-weight part of a partition must use an index pattern other than a union of classes of this period. This gives a restriction on constructions related to [Felix Huber's OEIS A397501](https://oeis.org/A397501/internal). We leave open the odd-row partition identity, including the case of unrestricted index sets. The [earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/255801) treats different subproblems.

## 3. Proof

Taking complements preserves the exceptional rows while changing the fraction to $1-ρ$. We may assume $ρ>1/2$. Let $U$ be the shift on cyclic vectors of length $q$, $M=I+U$ and $v=Mδ_0$. Starting from the mass at index zero, taking one Pascal step means applying $M$. Translating row $2m+1$ by $-m$ gives the vector

$$
x_m=U^{-m}M^{2m+1}δ_0=T^m v,\qquad T=MM^*=2I+U+U^{-1}.
$$

Reflection $j\mapsto1-j$ fixes $v$ and commutes with $T$. Thus $x_m$ lies in the reflection-invariant subspace. The $k$ pairs are $(i+1,-i)$ for $0\le i<k$. If $q$ is odd, $k+1$ is the single remaining fixed class. A reflection-invariant vector is determined by at most $c$ coordinates. At $q=1$ its initial mass is two at the sole point.

Translation permutes all selections, so it suffices to count fixed selections in the translated coordinates. For each such selection take the linear functional whose coefficient is $1-ρ$ at selected positions and $-ρ$ elsewhere. Its value at $v$ belongs to $\{-2ρ,1-2ρ,2-2ρ\}$, none of which is zero. The observation on $T^m v$ vanishes precisely at the desired ratio for the corresponding translated selection.

The self-adjoint map $T$ is positive semidefinite, and $v$ is orthogonal to its kernel because $\ker T=\ker M^*$. Applying the spectral theorem on the invariant subspace expresses each observation as a linear combination of at most $c$ distinct positive bases raised to the power $m$. Terms of eigenvalue zero disappear even at the initial row. Extending the exponent to a real variable and applying Rolle's theorem inductively bounds the distinct zeros by $c-1$.

For each pair record whether zero, one or two classes were selected. Add a bit for the fixed class when there is one. The two masses in each pair coincide, so every mask with a given record has the same observation. There are $2^r 3^k$ possible records. If at most one class in each pair is selected and the fixed class, if present, is omitted, the total is at most half of the row weight. This removes $2^k$ records. Full selection is a further excluded record because $ρ<1$. The union bound over the remaining records gives the stated estimate.

For example, at period 4 the general bound in the earlier Lean proof was 42 rows and the earlier reflection argument on paper gave 7. The new estimate gives 4. This comparison concerns upper bounds only.

## 4. Sources and scope

This development builds on the [public periodic Pascal proof](https://github.com/Ranbaixin/open-math-agents/tree/9bf3bf393397dbf44c882ff53d8632a4b7dc38e0/research/oeis-a397501) by the same project. The three source modules are [ExpZeros](https://github.com/Ranbaixin/open-math-agents/blob/9bf3bf393397dbf44c882ff53d8632a4b7dc38e0/research/oeis-a397501/proof/ExpZeros.lean), [Spectral](https://github.com/Ranbaixin/open-math-agents/blob/9bf3bf393397dbf44c882ff53d8632a4b7dc38e0/research/oeis-a397501/proof/Spectral.lean) and [Periodic](https://github.com/Ranbaixin/open-math-agents/blob/9bf3bf393397dbf44c882ff53d8632a4b7dc38e0/research/oeis-a397501/proof/Periodic.lean). The [earlier reflection argument](https://github.com/Ranbaixin/open-math-agents/blob/9bf3bf393397dbf44c882ff53d8632a4b7dc38e0/research/oeis-a397501/Threshold.md) counts all records except the two constant ones. Here the one-sided exclusion reduces the number considered by a further $2^k-1$. We formalize the dimension bound and this strengthened count in Lean 4.35. The effective cutoff for rational fractions in that note lies outside the present targets.

* [Kahane on Ramus' identity](https://www.fq.math.ca/Papers1/46_47-1/Kahane_12-08.pdf) and [Dobson on matrix representations](https://arxiv.org/abs/1610.09361) describe classical formulas for sums along arithmetic progressions.
* [Castro and Medina, Theorem 3.1](https://arxiv.org/pdf/1101.4682#page=4) record the expansion for certain signed binomial sums with power-of-two periods. Here centering the odd rows gives positive spectral bases for arbitrary periods and makes the same zero count applicable to every selected set.
* [Elkies' explanation of the exponential zero bound](https://mathoverflow.net/questions/83999/zeros-of-exponential-function) describes the classical Rolle argument. No priority claim is made for these ingredients or for the underlying mathematical observation.

## 5. Verification and authorship

Run `lake build Solution Challenge` using the pinned Lean toolchain and Mathlib revision. `Solution.lean` is self-contained apart from Mathlib. `Challenge.lean` has two deliberate placeholders for independent statement comparison. `comparator.json` specifies the two targets and allowed axioms. A local Lean build alone does not perform the comparison.

Ranbaixin directs and maintains this work. OpenAI Codex carried out the mathematical development, Lean formalization, adaptation and exposition. The repository uses Apache-2.0.

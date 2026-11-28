# The problems

Written by `tools/import_oeis.py`. The descriptions are this goal's own, from `words.toml`: each
says what the Lean statement says, and the Lean statement is what is judged.

Notation: p(n) is the n-th prime, with p(1) = 2; pi(x) is the number of primes up to x; phi is Euler's
totient; tau(n) is the number of divisors of n and sigma(n) is their sum; C(n, k) is a binomial coefficient.

| Problem | OEIS | Their theorem | In our words |
| --- | --- | --- | --- |
| `a40_conjecture` | [A000040](https://oeis.org/A000040) | `OeisA40.conjecture` | For every n >= 1: log(log(p(n+1))) - log(log(p(n))) < 1/n. |
| `a5132_conjecture` | [A005132](https://oeis.org/A005132) | `OeisA5132.conjecture` | Every natural number appears in Recaman's sequence. The sequence starts at 0; at step n it goes down by n when that lands on a positive number not yet visited, and up by n otherwise. |
| `a38098_conjecture1` | [A038098](https://oeis.org/A038098) | `OeisA38098.conjecture1` | For every exponent k > 2 and every n >= 2: pi((n+1)^k) / (n+1)^k < pi(n^k) / n^k. |
| `a38098_conjecture2` | [A038098](https://oeis.org/A038098) | `OeisA38098.conjecture2` | Two claims together. The values pi(n^2) / n^2 for n >= 1 are all different. And pi((n+1)^2) / (n+1)^2 < pi(n^2) / n^2 for every n > 15646. |
| `a67599_conjecture` | [A067599](https://oeis.org/A067599) | `OeisA67599.conjecture` | Some n >= 2 equals its own code. The code of n is the decimal number read off by writing each prime factor of n, smallest first, followed by its exponent: 6 = 2 * 3 has code 2131. The statement says such an n exists; a refutation shows that none does. |
| `a72200_conjecture` | [A072200](https://oeis.org/A072200) | `OeisA72200.conjecture` | No factorial has exactly 24 digits equal to 6 in decimal. |
| `a86766_conjecture1` | [A086766](https://oeis.org/A086766) | `OeisA86766.conjecture1` | CONTROL: a statement about a value left as sorry. |
| `a86766_conjecture2` | [A086766](https://oeis.org/A086766) | `OeisA86766.conjecture2` | Take n >= 2 that is not a power of 10. Write the decimal digits of n some number r >= 1 of times in a row, then a final digit 1. For at least one r the result is prime. |
| `a86766_conjecture3` | [A086766](https://oeis.org/A086766) | `OeisA86766.conjecture3` | CONTROL: a statement about a value left as sorry. |
| `a101779_conjecture` | [A101779](https://oeis.org/A101779) | `OeisA101779.conjecture` | For every n >= 1 there is a k such that k, 2k + 1, 3k + 2, and so on up to n*k + (n - 1) are all prime. |
| `a108569_conjecture` | [A108569](https://oeis.org/A108569) | `OeisA108569.conjecture` | List in increasing order the positive integers k with phi(k) = phi(k + phi(k)). Every member of the list after the first is even. |
| `a110835_conjecture` | [A110835](https://oeis.org/A110835) | `OeisA110835.conjecture` | For every n >= 1 and every m with 1 <= m < n, some prime lies between n*m and n*(m+1), ends included. In the statement's own terms: the least m >= 1 with no prime in that interval is at least n. |
| `a114216_conjecture` | [A114216](https://oeis.org/A114216) | `OeisA114216.conjecture` | Let a(0) = 0, and let a(n) be the largest odd divisor of a(n-1) + p(n). Then a(n) is not 1 for any n > 33900. |
| `a120424_conjecture1` | [A120424](https://oeis.org/A120424) | `OeisA120424.conjecture1` | Let f halve even numbers and leave odd numbers alone, and let a(0) = 1, a(1) = 3, a(n+2) = f(a(n+1)) + f(a(n)). The share of even terms among the first n terms tends to 1/2. |
| `a120424_conjecture2` | [A120424](https://oeis.org/A120424) | `OeisA120424.conjecture2` | In the sequence a(0) = 1, a(1) = 3, a(n+2) = f(a(n+1)) + f(a(n)), where f halves even numbers and leaves odd numbers alone, two neighbouring terms differ by exactly 1 infinitely often. |
| `a167918_conjecture_infinite` | [A167918](https://oeis.org/A167918) | `OeisA167918.conjecture_infinite` | Let S(n) = p(n) + p(n+1). For every n >= 1 there is a k > n such that S(n) divides S(k). |
| `a167918_conjecture1` | [A167918](https://oeis.org/A167918) | `OeisA167918.conjecture1` | Let S(n) = p(n) + p(n+1) and let a(n) be the least k > n such that S(n) divides S(k). Then S(a(n)) = 2 * S(n) for infinitely many n. |
| `a167918_conjecture2` | [A167918](https://oeis.org/A167918) | `OeisA167918.conjecture2` | Let S(n) = p(n) + p(n+1) and let a(n) be the least k > n such that S(n) divides S(k). Then the quotient S(a(n)) / S(n), rounded down, stays below one fixed bound for all n >= 1. |
| `a190969_conjecture_1` | [A190969](https://oeis.org/A190969) | `OeisA190969.conjecture_1` | Let a(0) = 0, a(1) = 1, a(n+2) = 5*a(n+1) - 8*a(n). For every odd prime p, the sum over k from 0 to p - 1 of a(4k) * C(2k, k)^3 / (-4096)^k is 0 modulo p^2. |
| `a190969_conjecture_2` | [A190969](https://oeis.org/A190969) | `OeisA190969.conjecture_2` | Let a(0) = 0, a(1) = 1, a(n+2) = 5*a(n+1) - 8*a(n). For every odd prime p that leaves remainder 1, 2 or 4 on division by 7, the sum over k from 0 to p - 1 of a(4k) * C(2k, k)^3 / (-4096)^k is 0 modulo p^3. |
| `a214560_conjecture` | [A214560](https://oeis.org/A214560) | `OeisA214560.conjecture` | The number of zeros in the binary expansion of n^2 tends to infinity: for every bound x, all large enough n have more than x zeros. |
| `a219838_conjecture_1` | [A219838](https://oeis.org/A219838) | `OeisA219838.conjecture_1` | Every n > 1 is a sum x + y with 1 <= x <= y such that (x*y)^2 + x*y + 1 is prime. |
| `a219838_conjecture_2` | [A219838](https://oeis.org/A219838) | `OeisA219838.conjecture_2` | Every n > 1157 is a sum x + y of positive integers such that (x*y)^2 + x*y - 1 and (x*y)^2 + x*y + 1 are both prime. |
| `a219838_conjecture_3` | [A219838](https://oeis.org/A219838) | `OeisA219838.conjecture_3` | For each prime p, every large enough n is a sum x + y of positive integers such that ((x*y)^p - 1) / (x*y - 1) is prime. |
| `a230241_conjecture` | [A230241](https://oeis.org/A230241) | `OeisA230241.conjecture` | Every n > 5 is a sum p + q with q >= 1 such that p, 3p - 10 and (p - 1)*q - 1 are all prime. |
| `a233549_conjecture_1` | [A233549](https://oeis.org/A233549) | `OeisA233549.conjecture_1` | Every n > 2 is a sum p + q with p prime and q >= 1 such that (phi(p) * phi(q))^4 + 1 is prime. |
| `a233549_conjecture_2` | [A233549](https://oeis.org/A233549) | `OeisA233549.conjecture_2` | For every n > 2 other than 26 there is a prime p < n such that (phi(p) * phi(n - p))^2 + 1 is prime. |
| `a233549_conjecture_3` | [A233549](https://oeis.org/A233549) | `OeisA233549.conjecture_3` | For every n > 3 other than 9 and 16 there is a prime p < n such that ((p + 1) * phi(n - p))^2 + 1 is prime. |
| `a237578_conjecture_1` | [A237578](https://oeis.org/A237578) | `OeisA237578.conjecture_1` | For every n > 2 there is a k with 0 < k < n such that pi(k*n) is prime. |
| `a237578_conjecture_2` | [A237578](https://oeis.org/A237578) | `OeisA237578.conjecture_2` | Exactly one k with 0 < k < n has pi(k*n) prime if and only if n is 5, 8 or 13. |
| `a237578_conjecture_3` | [A237578](https://oeis.org/A237578) | `OeisA237578.conjecture_3` | For every n >= 1 there is a k >= 1 with k < 3 * sqrt(n) + 3 such that pi(k*n) is prime. |
| `a245212_conjecture` | [A245212](https://oeis.org/A245212) | `OeisA245212.conjecture` | Let a(n) = n * tau(n) minus the sum of d * tau(d) over the divisors d of n with d < n. For n >= 1: a(n) = sigma(n) exactly when n is a power of 2. |
| `a262781_conjecture_1` | [A262781](https://oeis.org/A262781) | `OeisA262781.conjecture_1` | Every n > 6 can be written as x^2 + phi(y^2) + phi(z^2) with x >= 0 and 1 <= y <= z, where y or z is prime. |
| `a262781_conjecture_2` | [A262781](https://oeis.org/A262781) | `OeisA262781.conjecture_2` | Count the ways to write n as x^2 + phi(y^2) + phi(z^2) with x >= 0 and 1 <= y <= z, where y or z is prime. The count is exactly 1 if and only if n is one of 3, 5, 9, 10, 17, 20, 24, 25, 31, 36, 45, 73, 80, 101, 136, 145, 388, 649. |
| `a262781_conjecture_3` | [A262781](https://oeis.org/A262781) | `OeisA262781.conjecture_3` | For every n > 4: 2n = phi(p^2) + phi(x^2) + phi(y^2) for some prime p and some x, y with p <= x <= y. |

# Structural Obstructions, Trace-Polynomial Finiteness, and Exact Classification for Five-Element Extensions $\{1, 2, 4, 8, k\}$ in Perfect Difference Sets (Erdős Problem #707)

**Status note:** The printed Erdős Problem #707—asking whether every finite Sidon set $A \subset \mathbb{N}$ can be embedded into a cyclic perfect difference set modulo $q^2 + q + 1$ for some $q$ (or some prime power $q$)—was **already disproved** by Hall (1947, Theorem 4.3 and following paragraph, via $\{-8, -6, 0, 1, 4\}$) and independently by Alexeev and Mixon (2025, arXiv:2510.19804, via $\{1, 2, 4, 8, 13\}$ and Baer's polarity theorems, formalized in Lean). This note does not re-solve the printed question; it proves new, self-contained, all-order structural theorems governing the one-parameter family $A_k := \{1, 2, 4, 8, k\}$ across all cyclic projective planes and all Singer perfect difference sets.

---

## 1. Definitions and Preliminaries

A finite set $A \subset \mathbb{Z}$ is a **Sidon set** if all unordered pair sums $a + b$ ($a, b \in A$, $a \le b$) are distinct. For an integer $q \ge 2$, let $v := q^2 + q + 1$. A **cyclic perfect difference set (PDS)** of order $q$ is a subset $B \subset \mathbb{Z}/v\mathbb{Z}$ of cardinality $|B| = q + 1$ such that every nonzero residue $r \in (\mathbb{Z}/v\mathbb{Z}) \setminus \{0\}$ has a unique representation $r \equiv b_1 - b_2 \pmod v$ with $b_1, b_2 \in B$. We say that $A \subset \mathbb{Z}$ **embeds** into $B$ if reduction modulo $v$ maps $A$ injectively into $B$.

When $q$ is a prime power, a **Singer perfect difference set** of order $q$ is a set of the form
$$B = \{j \in \mathbb{Z}/v\mathbb{Z} : \operatorname{Tr}_{\mathbb{F}_{q^3}/\mathbb{F}_q}(\alpha g^j) = 0\},$$
where $\alpha \in \mathbb{F}_{q^3}^\times$ and $g \in \mathbb{F}_{q^3}^\times$ has projective order $v$ in $\mathbb{F}_{q^3}^\times / \mathbb{F}_q^\times$ (equivalently, any translate and unit dilate $d B_0 + s$ with $\gcd(d, v) = 1$ of a standard Singer hyperplane set $B_0$).

### Lemma 1.1 (Sidon criterion for $A_k$)
For $k \in \mathbb{N} = \{1, 2, 3, \dots\}$, the set $A_k = \{1, 2, 4, 8, k\}$ is a $5$-element Sidon set if and only if $k = 13$ or $k \ge 16$.

*Proof.* The subset $\{1, 2, 4, 8\}$ is Sidon, with positive pairwise differences $\{1, 2, 3, 4, 6, 7\}$ and pairwise sums $\{2, 3, 4, 5, 6, 8, 9, 10, 12, 16\}$. Adding $k \notin \{1, 2, 4, 8\}$ preserves the Sidon property iff $k$ introduces no repeated difference and $2k$ does not collide with an existing pairwise sum. For $1 \le k \le 15$: $k \in \{1, 2, 4, 8\}$ duplicate elements; $3-2=2-1$; $5-4=2-1$; $6-4=4-2$; $7-4=4-1$; $9-8=2-1$; $10-8=4-2$; $11-8=4-1$; $12-8=8-4$; $14-8=8-2$; $15-8=8-1$. For $k = 13$, the new differences $\{5, 9, 11, 12\}$ are disjoint from $\{1, 2, 3, 4, 6, 7\}$ and $2 \cdot 13 = 26 > 16$. For $k \ge 16$, every new difference satisfies $k - a \ge 8 > 7$ ($a \in \{1, 2, 4, 8\}$) and $2k \ge 32 > 16$. $\square$

### Lemma 1.2 (Baer–Hall–Alexeev–Mixon $2$-invariance and $q \ge 8$)
*The parity and $2$-invariance parts are due to Baer (1946), Hall (1947), and Alexeev–Mixon (2025); we include a self-contained proof together with the direct exclusion of $q \in \{2, 4, 6\}$.* Suppose $B \subset \mathbb{Z}/v\mathbb{Z}$ ($v = q^2 + q + 1$, $q \ge 2$) is a cyclic PDS containing $\{1, 2, 4, 8\}$ injectively modulo $v$. Then:
1. $q$ is even and $q \ge 8$ (hence $v \ge 73$);
2. $2B = B$ in $\mathbb{Z}/v\mathbb{Z}$ (so $2^m x \in B$ for all $x \in B$ and all $m \ge 0$);
3. $0 \notin B$.

*Proof.* Form the cyclic projective plane $\Pi(B)$ with points $\mathbb{Z}/v\mathbb{Z}$ and lines $L_t := B + t$. The map $\pi(x) := B - x$ is a bijection satisfying $x \in \pi(y) \iff x + y \in B \iff y \in \pi(x)$, so $\pi$ is a polarity of $\Pi(B)$. A point $x$ is **absolute** iff $2x \in B$. Because $v = q^2 + q + 1$ is odd, $\gcd(2, v) = 1$, so the set of absolute points $A_\pi = 2^{-1} B$ has cardinality $q + 1$.

If $p$ is absolute, then $\pi(p)$ contains no other absolute point (if $x \in \pi(p) \setminus \{p\}$ were absolute, $\pi(x)$ would contain both $p$ and $x$, forcing $\pi(x) = \pi(p)$ and $x = p$). If $p$ is non-absolute, then the non-absolute points $x \in \pi(p)$ pair up under the fixed-point-free involution $x \mapsto \pi(p) \cap \pi(x)$ (if $y = \pi(p) \cap \pi(x)$ were absolute, $\pi(y)$ would meet $\pi(p)$ at both $x$ and $y$, forcing $y = p$, contradiction). Thus every non-absolute line carries an even number of non-absolute points.

Since $\{1, 2, 4, 8\} \subset B$ injectively, $1, 2, 4$ are three distinct absolute points on the line $L_0 = B$.
- If $q$ were odd, then $q + 1$ is even, so every non-absolute line carries an even number of absolute points and every absolute line carries exactly $1$. Taking $p = 1 \in A_\pi$, each of the $q$ lines through $1$ other than $\pi(1)$ is non-absolute and contains $1$, hence contains at least one other absolute point. Since $|A_\pi \setminus \{1\}| = q$, every line through $1$ contains at most $2$ absolute points, contradicting $\{1, 2, 4\} \subset L_0 \cap A_\pi$. Thus $q$ is even.
- With $q$ even, $q + 1$ is odd, so every line carries an odd number of absolute points (at least $1$). If $L_0$ contained a non-absolute point $r$, each of the $q + 1$ lines through $r$ would contain an absolute point distinct from $r$; since $|A_\pi| = q + 1$, every line through $r$—including $L_0$—would contain exactly $1$ absolute point, contradicting $|L_0 \cap A_\pi| \ge 3$. Hence every point of $L_0 = B$ is absolute: $B \subseteq 2^{-1} B$, so $2B = B$.

For (3), $0 \in B$ would give $2 - 1 \equiv 1 - 0 \pmod v$, repeating the nonzero difference $1$.

Finally, $2B = B$ excludes $q \in \{2, 4, 6\}$ directly (without Bruck–Ryser or Tarry):
- $q = 2$ ($v = 7$): $8 \equiv 1 \pmod 7$, violating injectivity of $\{1, 2, 4, 8\}$.
- $q = 4$ ($v = 21$): $8 \in B \implies 16 \in B$, giving $1 - 16 \equiv 6 \equiv 8 - 2 \pmod{21}$ with $1 \not\equiv 8 \pmod{21}$, a repeated nonzero difference.
- $q = 6$ ($v = 43$): $2^7 = 128 \equiv 42 \pmod{43}$, so $1 \in B \implies 42 \in B \implies 2 \cdot 42 \equiv 41 \in B$, giving $42 - 41 \equiv 1 \equiv 2 - 1 \pmod{43}$ with $42 \not\equiv 2 \pmod{43}$, a repeated nonzero difference.

Thus $q \ge 8$ is even and $v \ge 73$. $\square$

---

## 2. Theorem 1: Sharp Baer $2$-Orbit Dichotomy and Exact $|d - c| \le 8$ Threshold

### Theorem 1 (Type I Obstruction for All Cyclic Projective Planes)
Let $k \in \mathbb{N}$ be such that $A_k = \{1, 2, 4, 8, k\}$ is Sidon, and suppose $k$ satisfies
$$2^b k = 2^a + 2^d - 2^c \qquad (a, b, c, d \in \mathbb{Z}_{\ge 0},\ c \notin \{a, d\}).$$
1. **(Exact Dichotomy)** If $A_k$ embeds into any cyclic perfect difference set $B \subset \mathbb{Z}/v\mathbb{Z}$ of order $q$, then $q \ge 8$ is even and at least one of the following holds:
   - *(Branch 1)* $v \mid (2^{|d - c|} - 1)$ and $2^b k \equiv 2^a \pmod v$;
   - *(Branch 2)* $v \mid (2^{|a - c|} - 1)$ and $2^b k \equiv 2^d \pmod v$.
2. **(Sharp Threshold $|d - c| \le 8$)** If $0 \le d - b \le 3$ and $1 \le |d - c| \le 8$ (or symmetrically $0 \le a - b \le 3$ and $1 \le |a - c| \le 8$), then $A_k$ embeds into **no** cyclic perfect difference set of **any** order $q$ (Desarguesian or non-Desarguesian).
3. **(Exact Sharpness at $|d - c| = 9$)** The threshold $8$ is sharp. Taking $a = 13, b = 0, c = 9, d = 0$ gives $0 \le d - b \le 3$, $|d - c| = 9$, and $k^* = 2^{13} + 2^0 - 2^9 = 7681 \equiv 16 \pmod{73}$. The set $A_{7681}$ is Sidon and embeds injectively into the order-$8$ cyclic PDS $B_8 = \{1, 2, 4, 8, 16, 32, 64, 55, 37\} \pmod{73}$.

*Proof.*
**(1)** By Lemma 1.2, $q \ge 8$ is even and $2B = B$, so $2^b k, 2^a, 2^d, 2^c \in B$ modulo $v$, with
$$(2^b k) - 2^a \equiv 2^d - 2^c \pmod v.$$
By uniqueness of nonzero differences in $B$:
- If both sides vanish modulo $v$, then $2^d \equiv 2^c \pmod v$ (equivalently $v \mid 2^{|d - c|} - 1$, since $v$ is odd) and $2^b k \equiv 2^a \pmod v$ (Branch 1).
- If both sides are nonzero modulo $v$, uniqueness forces $2^b k \equiv 2^d \pmod v$ and $2^a \equiv 2^c \pmod v$ (equivalently $v \mid 2^{|a - c|} - 1$, Branch 2).

**(2)** By symmetry of $a$ and $d$, assume $0 \le d - b \le 3$ and $1 \le |d - c| \le 8$.
- Branch 2 gives $2^b k \equiv 2^d \pmod v$; cancelling $2^b$ (since $\gcd(2, v) = 1$) yields $k \equiv 2^{d - b} \in \{1, 2, 4, 8\} \pmod v$, violating injectivity of $A_k \hookrightarrow B \pmod v$.
- Branch 1 requires $v \mid (2^r - 1)$ with $r = |d - c| \in \{1, \dots, 8\}$ and $v = q^2 + q + 1 \ge 73$ ($q \ge 8$ even). Checking each $r$:
  - $1 \le r \le 6$: $2^r - 1 \le 63 < 73 \le v$, impossible.
  - $r = 7$: $2^7 - 1 = 127$ is prime, and $10^2 + 10 + 1 = 111 < 127 < 133 = 11^2 + 11 + 1$, so $127$ is not of the form $q^2 + q + 1$.
  - $r = 8$: $2^8 - 1 = 255 = 3 \cdot 5 \cdot 17$; its divisors $\ge 73$ are $85$ and $255$, neither of the form $q^2 + q + 1$ ($73 < 85 < 91$ and $241 < 255 < 273$).

Hence neither branch holds, so $A_k$ embeds into no cyclic PDS of any order $q$.

**(3)** For $r = 9$, $2^9 - 1 = 511 = 7 \cdot 73$ with $73 = 8^2 + 8 + 1$. The integer $k^* = 7681 = 105 \cdot 73 + 16 \ge 16$ makes $A_{7681}$ Sidon by Lemma 1.1 and reduces to $16 \notin \{1, 2, 4, 8\}$ modulo $73$. The set $B_8 = \{2^j \bmod 73 : 0 \le j \le 8\} = \{1, 2, 4, 8, 16, 32, 64, 55, 37\}$ is a cyclic PDS of order $8$ containing $\{1, 2, 4, 8, 16\}$. $\square$

### Corollary 2.1 (Infinite Non-Affine Forbidden Families)
Setting $b = 0$, $d \in \{0, 1, 2, 3\}$, and $c \in \{0, \dots, d + 8\} \setminus \{d\}$ yields infinitely many pairwise non-affine $5$-element Sidon sets $A_k$ embedding into no cyclic PDS of any order, including $k = 13 = 2^4 + 2^0 - 2^2$ (Alexeev–Mixon 2025), $k = 2^a - (2^r - 1)$ ($1 \le r \le 8$), and $k = 2^a + (2^r - 1)$ ($1 \le r \le 3$) for all sufficiently large $a$.

---

## 3. Theorem 2: Unconditional Obstruction with Arbitrarily High Binary and NAF Weight

Every integer in Theorem 1 has signed-binary (non-adjacent form, NAF) weight at most $3$. Theorem 2 produces an infinite family of $5$-element Sidon sets with arbitrarily large binary and NAF weights that still embed in **no** cyclic projective plane of **any** order.

### Theorem 2 (High-Weight Forbidden Family for All Cyclic Projective Planes)
For every integer $s \ge 1$, define
$$k_{3s} := \frac{4^{3s} - 1}{3} = \sum_{j=0}^{3s - 1} 4^j \qquad (k_3 = 21,\ k_6 = 1365,\ k_9 = 87381,\ \dots).$$
Then:
1. $A_{k_{3s}} = \{1, 2, 4, 8, k_{3s}\}$ is a $5$-element Sidon set, and both the binary Hamming weight and the minimal signed-digit (NAF) weight of $k_{3s}$ equal $3s \to \infty$.
2. For every $s \ge 1$, $A_{k_{3s}}$ embeds into **no** cyclic perfect difference set $B \subset \mathbb{Z}/v\mathbb{Z}$ of **any** order $q \ge 2$.
3. **(Essentiality of $3 \mid k$ in Case B)** The divisibility $3 \mid k$ is essential to rule out Case B ($4k \equiv k \pmod v$ without $v \mid k$): the integer $k = 91 = 273/3$ satisfies $3 \cdot 91 = 273 \equiv 0 \pmod{273}$ with $3 \nmid 91$, and $A_{91}$ embeds injectively into a cyclic Singer PDS of order $q = 16$ ($v = 273$).

*Proof.*
**(1)** Since $k_{3s} \ge k_3 = 21 \ge 16$, $A_{k_{3s}}$ is Sidon by Lemma 1.1. In binary, $k_{3s} = \sum_{j=0}^{3s-1} 2^{2j}$ has alternating bits $1010\dots 01$ with no adjacent $1$s; hence this representation is already the unique NAF of $k_{3s}$, with both binary weight and NAF weight equal to $3s$.

**(2)** Suppose $A_{k_{3s}}$ embeds into a cyclic PDS $B \subset \mathbb{Z}/v\mathbb{Z}$ of order $q$. By Lemma 1.2, $q \ge 8$ is even, $2B = B$, and $0 \notin B$. Thus $4k_{3s}, k_{3s}, 4^{3s}, 1 \in B$ modulo $v$, and
$$(4k_{3s}) - k_{3s} = 3k_{3s} = 4^{3s} - 1 \equiv 4^{3s} - 1 \pmod v.$$
By uniqueness of nonzero differences in $B$:
- *Case A (nonzero common difference):* $k_{3s} \equiv 1 \pmod v$, contradicting injectivity of $A_{k_{3s}} \hookrightarrow B \pmod v$.
- *Case B (both differences are $0 \pmod v$):* $4k_{3s} \equiv k_{3s} \pmod v$, i.e., $v \mid 3k_{3s}$.

For every integer $q$, $4v = (2q + 1)^2 + 3$. Modulo $9$, the squares are $\{0, 1, 4, 7\}$, so $(2q + 1)^2 \not\equiv 6 \pmod 9$; hence $9 \nmid v$ and $v_3(v) \in \{0, 1\}$. Meanwhile, since $4 \equiv 1 \pmod 3$,
$$k_{3s} = \sum_{j=0}^{3s - 1} 4^j \equiv 3s \equiv 0 \pmod 3,$$
so $v_3(k_{3s}) \ge 1 \ge v_3(v)$. Combining $v \mid 3k_{3s}$ with $v_3(v) \le v_3(k_{3s})$ forces $v \mid k_{3s}$, i.e., $k_{3s} \equiv 0 \pmod v$, contradicting $0 \notin B$ (Lemma 1.2(3)).

**(3)** For $q = 16$ ($v = 273 = 3 \cdot 91$), constructing the Singer PDS from the primitive polynomial $x^{12} + x^6 + x^4 + x + 1$ over $\mathbb{F}_2$ yields a unit dilate $B_{16} \subset \mathbb{Z}/273\mathbb{Z}$ containing $\{1, 2, 4, 8, 91\}$ (verified explicitly in both `verify_all.py` and `verify_independent.py`). $\square$

---

## 4. Theorem 3: Exact $\mathbb{F}_2[u]$ Trace-Polynomial Criterion and Exact Degree Law for All Singer Planes

Define polynomials $P_k(u) \in \mathbb{F}_2[u]$ ($k \ge 0$) by
$$P_0(u) = 1, \qquad P_1(u) = 0, \qquad P_2(u) = 0, \qquad P_{k+3}(u) = u\bigl(P_{k+1}(u) + P_k(u)\bigr) \quad (k \ge 0).$$
The initial terms are $P_3 = u$, $P_4 = 0$, $P_5 = u^2$, $P_6 = u^2$, $P_7 = u^3$, $P_8 = 0$, $P_9 = u^4 + u^3$, $P_{10} = u^4$, $P_{11} = u^5 + u^4$.

### Theorem 3 (Exact Singer Criterion, Degree Law, and Valuation Bound)
1. **(Exact Singer Criterion)** Let $k \in \mathbb{N}$ be such that $A_k = \{1, 2, 4, 8, k\}$ is Sidon, and let $q$ be a prime power. Then $A_k$ embeds into a Singer perfect difference set of order $q$ if and only if $q = 2^m$ with $m \ge 3$ and there exists $u \in \mathbb{F}_{2^m} \setminus \{0, 1\}$ such that:
   - (i) $X^3 + uX + u$ is irreducible over $\mathbb{F}_{2^m}$;
   - (ii) a root $x \in \mathbb{F}_{2^{3m}}$ of $X^3 + uX + u$ has projective order $v = 4^m + 2^m + 1$ in $\mathbb{F}_{2^{3m}}^\times / \mathbb{F}_{2^m}^\times$, and $k \not\equiv 1, 2, 4, 8 \pmod v$;
   - (iii) $P_k(u) = 0$ in $\mathbb{F}_{2^m}$.
2. **(Squaring Identity)** For every $j \ge 0$, $P_{2j}(u) = P_j(u)^2$ in $\mathbb{F}_2[u]$.
3. **(Exact Degree Law)** For every $k \ge 1$: $P_k(u) = 0$ iff $k = 2^r$ ($r \ge 0$); otherwise, writing $k = 2^a t$ with $a \ge 0$ and $t \ge 3$ odd, $P_k(u)$ is nonzero of exact degree
   $$\deg P_k(u) = 2^a \frac{t - 1}{2}.$$
4. **(Valuation Bound and Reduced Degree)** For every $k \ge 0$, $v_u(P_k) \ge \lceil k/3 \rceil$ (with $v_u(0) = +\infty$). Hence for every odd $t \ge 3$, the reduced polynomial $\widetilde{P}_t(u) := P_t(u)/u^{v_u(P_t)} \in \mathbb{F}_2[u]$ has constant term $1$ and satisfies
   $$\deg \widetilde{P}_t(u) \le \frac{t - 1}{2} - \left\lceil \frac{t}{3} \right\rceil = \left\lfloor \frac{t - 3}{6} \right\rfloor.$$

*Proof.*
**(1)** *Necessity.* Suppose $A_k$ embeds into a Singer PDS $B = \{j \bmod v : \operatorname{Tr}(\alpha g^j) = 0\}$ of prime-power order $q$, where $\operatorname{Tr} := \operatorname{Tr}_{\mathbb{F}_{q^3}/\mathbb{F}_q}$, $\alpha \in \mathbb{F}_{q^3}^\times$, and $g \in \mathbb{F}_{q^3}^\times$ has projective order $v = q^2 + q + 1$. By Lemma 1.2, $q = 2^m$ with $m \ge 3$ ($v \ge 73$) and $2B = B$.

For every $j \in B$, squaring $\operatorname{Tr}(\alpha g^j) = 0$ in characteristic $2$ gives $\operatorname{Tr}(\alpha^2 g^{2j}) = 0$, while $2B = B$ gives $\operatorname{Tr}(\alpha g^{2j}) = 0$. As $j$ ranges over $B$, $2j$ also ranges over all $q + 1$ elements of $B$, so $\{g^{2j} : j \in B\}$ represents all $q + 1$ projective points of the $2$-dimensional $\mathbb{F}_q$-hyperplane $H_\alpha := \ker \operatorname{Tr}(\alpha \cdot)$. Thus $H_\alpha \subseteq H_{\alpha^2}$, so $H_\alpha = H_{\alpha^2}$. By nondegeneracy of the trace pairing on $\mathbb{F}_{q^3}/\mathbb{F}_q$, $\alpha^2 = c\alpha$ for some $c \in \mathbb{F}_q^\times$, hence $\alpha = c \in \mathbb{F}_q^\times$. Cancelling $\alpha$ gives $B = \{j \bmod v : \operatorname{Tr}(g^j) = 0\}$.

Since $g$ has projective order $v \ge 73 > 1$, $g \notin \mathbb{F}_q$, so its minimal polynomial over $\mathbb{F}_q$ is an irreducible cubic $X^3 + c_2 X^2 + a X + b \in \mathbb{F}_q[X]$. Because $1 \in B$, $c_2 = \operatorname{Tr}(g) = 0$, so $g^3 + ag + b = 0$. Irreducibility gives $b \ne 0$, and $a \ne 0$ (if $a = 0$, then $g^3 = b \in \mathbb{F}_q^\times$, contradicting projective order $v \ge 73 > 3$).

Set $x := (a/b)g \in \mathbb{F}_{q^3}^\times$ and $u := a^3/b^2 \in \mathbb{F}_q^\times$. Because $a/b \in \mathbb{F}_q^\times$, $x$ has the same projective order $v$ as $g$ and satisfies $\operatorname{Tr}(x^j) = (a/b)^j \operatorname{Tr}(g^j)$, so $B = \{j \bmod v : \operatorname{Tr}(x^j) = 0\}$. Moreover,
$$x^3 + ux + u = \frac{a^3}{b^3}(g^3 + ag + b) = 0,$$
so $X^3 + uX + u$ is irreducible over $\mathbb{F}_q$. Note $u \ne 1$, because $x^3 + x + 1 = 0 \implies x^7 = 1$, contradicting projective order $v \ge 73$. Finally, $\operatorname{Tr}(1) = 3 = 1$, $\operatorname{Tr}(x) = 0$, $\operatorname{Tr}(x^2) = \operatorname{Tr}(x)^2 = 0$, and multiplying $x^3 = u(x + 1)$ by $x^j$ and taking $\operatorname{Tr}$ yields $\operatorname{Tr}(x^{j+3}) = u(\operatorname{Tr}(x^{j+1}) + \operatorname{Tr}(x^j))$. By induction, $\operatorname{Tr}(x^j) = P_j(u)$ for all $j \ge 0$, so $k \bmod v \in B$ yields $P_k(u) = 0$, and injectivity gives $k \not\equiv 1, 2, 4, 8 \pmod v$.

*Sufficiency.* Given $m \ge 3$ and $u \in \mathbb{F}_{2^m} \setminus \{0, 1\}$ satisfying (i)–(iii), let $x \in \mathbb{F}_{2^{3m}}$ be a root of $X^3 + uX + u$. By (i) and (ii), $B := \{j \bmod v : \operatorname{Tr}(x^j) = 0\}$ is a Singer PDS of order $q = 2^m$, with $\operatorname{Tr}(x^j) = P_j(u)$. Since $P_1 = P_2 = P_4 = P_8 = 0$ identically and $P_k(u) = 0$, we have $\{1, 2, 4, 8, k \bmod v\} \subseteq B$, and $v \ge 73 > 8$ together with $k \not\equiv 1, 2, 4, 8 \pmod v$ ensures injectivity.

**(2)** Over $\mathbb{F}_2(u)$, the formal derivative of $X^3 + uX + u$ is $X^2 + u$, whose unique root $u^{1/2}$ evaluates the cubic to $u \ne 0$, so $X^3 + uX + u$ is separable with roots $\alpha_1, \alpha_2, \alpha_3 \in \overline{\mathbb{F}_2(u)}$. The power sums $S_j := \alpha_1^j + \alpha_2^j + \alpha_3^j$ satisfy $S_0 = 1$, $S_1 = 0$, $S_2 = S_1^2 = 0$, and $S_{j+3} = u(S_{j+1} + S_j)$, so $P_j(u) = S_j$ for all $j \ge 0$. In characteristic $2$, $P_{2j}(u) = \alpha_1^{2j} + \alpha_2^{2j} + \alpha_3^{2j} = (\alpha_1^j + \alpha_2^j + \alpha_3^j)^2 = P_j(u)^2$.

**(3)** Strong induction on $k \ge 1$. Base cases: $P_1 = P_2 = 0$ and $P_3(u) = u$ has degree $1 = (3 - 1)/2$.
- For $k = 2j$ ($j \ge 2$): $P_k = P_j^2$ by (2), which immediately preserves both clauses.
- For odd $k = 2m + 1 \ge 5$ ($m \ge 2$): $P_{2m+1}(u) = u(P_{2m-1}(u) + P_{2m-2}(u))$. By the induction hypothesis, $\deg P_{2m-1} = m - 1$. Meanwhile, $P_{2m-2} = P_{m-1}^2$: if $m - 1$ is a power of $2$, then $P_{2m-2} = 0$; otherwise $m - 1 = 2^b s$ ($s \ge 3$ odd), so $\deg P_{2m-2} = 2 \deg P_{m-1} = 2^b(s - 1) = (m - 1) - 2^b \le m - 2 < m - 1$. Hence no leading-term cancellation occurs, so $P_{2m+1} \ne 0$ and $\deg P_{2m+1} = 1 + (m - 1) = m = (k - 1)/2$.

**(4)** Strong induction on $k \ge 0$: $v_u(P_0) = 0 = \lceil 0/3 \rceil$, $v_u(P_1) = v_u(P_2) = +\infty$, and for $k \ge 3$,
$$v_u(P_k) = 1 + v_u(P_{k-2} + P_{k-3}) \ge 1 + \min\bigl(v_u(P_{k-2}), v_u(P_{k-3})\bigr) \ge 1 + \left\lceil \frac{k - 3}{3} \right\rceil = \left\lceil \frac{k}{3} \right\rceil.$$
For odd $t \ge 3$, checking $t \equiv 1, 3, 5 \pmod 6$ gives $\frac{t - 1}{2} - \lceil \frac{t}{3} \rceil = \lfloor \frac{t - 3}{6} \rfloor$. $\square$

---

## 5. Theorem 4: Exact Order-Pinning, Universal Finiteness, Sharp Order Bound, and Complete Classification for $13 \le k \le 65$

### Lemma 5.1 (Exact Order-Pinning Lemma)
Suppose $m \ge 3$ and $u \in \mathbb{F}_{2^m} \setminus \{0, 1\}$ satisfies conditions (i) and (ii) of Theorem 3(1). Let $d := [\mathbb{F}_2(u) : \mathbb{F}_2]$. Then **$m = d$**.

*Proof.* Since $u \in \mathbb{F}_{2^m}$, $\mathbb{F}_{2^d} = \mathbb{F}_2(u) \subseteq \mathbb{F}_{2^m}$ with $d \mid m$. Because $X^3 + uX + u \in \mathbb{F}_{2^d}[X]$ is irreducible over $\mathbb{F}_{2^m}$, it is irreducible over $\mathbb{F}_{2^d}$, so its root $x$ lies in the unique cubic extension $\mathbb{F}_{2^{3d}}$ of $\mathbb{F}_{2^d}$ inside $\mathbb{F}_{2^{3m}}$. Taking the norm yields
$$x^{4^d + 2^d + 1} = N_{\mathbb{F}_{2^{3d}}/\mathbb{F}_{2^d}}(x) \in \mathbb{F}_{2^d}^\times \subseteq \mathbb{F}_{2^m}^\times.$$
Thus the projective order of $x$ in $\mathbb{F}_{2^{3m}}^\times / \mathbb{F}_{2^m}^\times$ divides $4^d + 2^d + 1$. By condition (ii), this projective order equals $4^m + 2^m + 1$, forcing $4^m + 2^m + 1 \le 4^d + 2^d + 1$ and hence $m = d$. $\square$

### Lemma 5.2 (Elementary Cauchy–Schwarz Residue Bound and Existence of Unit Dilates)
Let $B_1 \subset \mathbb{Z}/v\mathbb{Z}$ ($v = q^2 + q + 1$) be any cyclic PDS of order $q \ge 2$.
1. For every divisor $d \ge 2$ of $v$,
   $$|B_1 \cap d\mathbb{Z}/v\mathbb{Z}| \le \frac{q + 1}{d} + \frac{d - 1}{d}\sqrt{q} < \frac{q + 1}{d} + \sqrt{q}.$$
2. For every prime $m \ge 11$ and any $g_0 \in \mathbb{F}_{2^{3m}}^\times$ of projective order $v = 4^m + 2^m + 1$, the Baer-invariant Singer PDS $B_1 = \{j \bmod v : \operatorname{Tr}_{\mathbb{F}_{2^{3m}}/\mathbb{F}_{2^m}}(g_0^j) = 0\}$ of order $q = 2^m$ contains at least one unit $b \in (\mathbb{Z}/v\mathbb{Z})^\times$, so $B := b^{-1} B_1$ is a Singer PDS of order $q = 2^m$ containing $\{2^r \bmod v : r \ge 0\}$. *(For eventual existence of $\{1, 2, 4, 8\}$ in even-order Singer PDSs, cf. Sawin, MathOverflow 503157; the self-contained Cauchy–Schwarz bound here gives an explicit threshold $m \ge 11$.)*

*Proof.*
**(1)** For $r \in \{0, \dots, d - 1\}$, set $n_r := |\{b \in B_1 : b \equiv r \pmod d\}|$. Then $\sum_{r=0}^{d-1} n_r = q + 1$. Counting ordered pairs $(b_1, b_2)$ of distinct elements of $B_1$ with $b_1 \equiv b_2 \pmod d$ yields $\sum_{r=0}^{d-1} n_r(n_r - 1) = v/d - 1$, hence $\sum_{r=0}^{d-1} n_r^2 = v/d + q$. Applying Cauchy–Schwarz to $n_1, \dots, n_{d-1}$ gives
$$n_0^2 + \frac{(q + 1 - n_0)^2}{d - 1} \le \frac{v}{d} + q.$$
Multiplying by $d(d - 1)$ and rearranging $d^2 n_0^2 - 2d(q + 1) n_0 + d(q + 1)^2 = (d n_0 - (q + 1))^2 + (d - 1)(q + 1)^2$ gives
$$(d n_0 - (q + 1))^2 \le (d - 1)\bigl(q^2 + (d + 1)q + 1 - (q^2 + 2q + 1)\bigr) = (d - 1)^2 q.$$
Taking square roots yields $n_0 \le \frac{q + 1}{d} + \frac{d - 1}{d}\sqrt{q}$.

**(2)** Let $m \ge 11$ be prime, $q = 2^m$, and $v = 4^m + 2^m + 1 = (8^m - 1)/(2^m - 1)$. Since $m$ is odd, $2^m \equiv 2 \pmod 3$, so $3 \nmid (2^m - 1)$ and $\gcd(v, 2^m - 1) = \gcd(3, 2^m - 1) = 1$. Hence for every prime divisor $p \mid v$, $\operatorname{ord}_p(2)$ divides $3m$ and does not divide $m$, so $\operatorname{ord}_p(2) \in \{3, 3m\}$. If $\operatorname{ord}_p(2) = 3$, then $p = 7$; if $\operatorname{ord}_p(2) = 3m$, then $3m \mid (p - 1)$ and $p$ is odd, so $p \ge 6m + 1$.

Let $\omega(v)$ be the number of distinct prime divisors of $v$. Because every prime divisor $p \ne 7$ satisfies $p \ge 6m + 1$ and $v < 2 \cdot 4^m = 2^{2m+1}$, we have $(6m + 1)^{\omega(v) - 1} < 2^{2m+1}$, so
$$\omega(v) \le 1 + \frac{2m + 1}{\log_2(6m + 1)} < 1 + \frac{2m + 1}{6} < m \qquad (m \ge 11,\ 6m + 1 \ge 67 > 2^6).$$
By (1) and the union bound over all prime divisors $p \mid v$:
$$|B_1 \setminus (\mathbb{Z}/v\mathbb{Z})^\times| \le \sum_{p \mid v} \left(\frac{q + 1}{p} + \sqrt{q}\right) \le (q + 1)\left(\frac{1}{7} + \frac{\omega(v)}{6m + 1}\right) + \omega(v)\sqrt{q}.$$
For $m \ge 11$, $\frac{1}{7} + \frac{m}{6m + 1} < \frac{1}{7} + \frac{1}{6} < \frac{1}{3}$, while $m \cdot 2^{m/2} < \frac{1}{2} \cdot 2^m$ (at $m = 11$, $11 \cdot 2^{5.5} < 498 < 1024 = 2^{10}$, and $m 2^{-m/2}$ is strictly decreasing for $m \ge 3$). Hence
$$|B_1 \setminus (\mathbb{Z}/v\mathbb{Z})^\times| < \frac{1}{3}(q + 1) + \frac{1}{2} q < q + 1 = |B_1|,$$
so $B_1$ contains a unit $b \in (\mathbb{Z}/v\mathbb{Z})^\times$. Setting $B := b^{-1} B_1$ gives a Singer PDS of order $q = 2^m$ with $1 \in B$ and $2B = B$, hence $\{2^r \bmod v : r \ge 0\} \subseteq B$. $\square$

### Theorem 4 (Universal Finiteness Dichotomy, Effective Order Bound, and Complete Classification for $13 \le k \le 65$)
1. **(Universal Finiteness Dichotomy & Effective Bound)** Let $k \in \mathbb{N}$ be such that $A_k = \{1, 2, 4, 8, k\}$ is Sidon.
   - If $k = 2^r$ ($r \ge 4$), then $A_k$ embeds into **infinitely many** Singer perfect difference sets (including every prime $m \ge 11$ with $4^m + 2^m + 1 > 2^r$).
   - If $k = 2^a t$ with $a \ge 0$ and $t \ge 3$ odd, then $A_k$ embeds into a Singer PDS of prime-power order $q$ **only** if $q = 2^m$ where $m \ge 3$ is the degree of an irreducible factor of $\widetilde{P}_t(u)$ in $\mathbb{F}_2[u]$. In particular, $A_k$ embeds into **at most finitely many** Singer sets across all prime powers $q$, and every admissible order satisfies
     $$q = 2^m \le 2^{\lfloor (t - 3)/6 \rfloor}.$$
2. **(Infinite $2$-Adic Singer-Forbidden Family)** For each of the $17$ odd integers
   $$t \in \{3, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29, 31, 49, 57, 61, 121\}$$
   and **every** $a \ge 0$ with $k = 2^a t$ Sidon, $A_{2^a t}$ embeds into **no** Singer PDS of **any** prime-power order $q$. (For $t \le 19$ odd, this is immediate by hand because $\deg \widetilde{P}_t \le \lfloor (t-3)/6 \rfloor \le 2$; for the remaining $8$ values of $t$, every irreducible factor of $\widetilde{P}_t(u)$ in $\mathbb{F}_2[u]$ has degree $\le 2$, verified by exact $\mathbb{F}_2[u]$ factorization in `verify_all.py`.)
3. **(Complete Classification for All $51$ Sidon Integers $13 \le k \le 65$ and Exact Sharpness of the Order Bound)** Across **all** prime-power orders $q < \infty$, the exact set of Singer orders $q$ into which $A_k$ embeds for the $51$ Sidon integers $k \in \{13\} \cup \{16, 17, \dots, 65\}$ is:
   - $k \in \{16, 32, 64\}$ (powers of $2$): infinitely many orders $q = 2^m$;
   - $k = 37$: **uniquely** $q = 8$ ($v = 73$, irreducible factor $u^3 + u^2 + 1 \mid \widetilde{P}_{37}$); hence $k = 37$ is the smallest non-power-of-$2$ Sidon integer admitting any Singer embedding;
   - $k = 55$: **precisely** $q \in \{8, 32\}$ ($v \in \{73, 1057\}$, irreducible factors $u^3 + u^2 + 1$ and $u^5 + u^4 + u^3 + u^2 + 1$ of $\widetilde{P}_{55}$);
   - $k = 59$: **uniquely** $q = 512$ ($m = 9$, $v = 262{,}657$, prime, irreducible factor $\widetilde{P}_{59}(u) = u^9 + u^8 + u^5 + u + 1$), which attains **exact equality** in the universal bound $q \le 2^{\lfloor (59 - 3)/6 \rfloor} = 2^9 = 512$;
   - all remaining **$45$** Sidon integers $k \in [13, 65]$: **zero** Singer embeddings at any prime-power order $q$.

*Proof.*
**(1)** For $k = 2^r$ ($r \ge 4$), Lemma 5.2(2) provides a Singer PDS $B$ of order $q = 2^m$ containing $\{1, 2, 4, 8, 2^r \bmod v\}$ for every prime $m \ge 11$; whenever $4^m + 2^m + 1 > 2^r$, the five elements $1, 2, 4, 8, 2^r$ are pairwise distinct modulo $v$, giving infinitely many embeddings.

Now let $k = 2^a t$ with $a \ge 0$ and $t \ge 3$ odd. Suppose $A_k$ embeds into a Singer PDS of prime-power order $q$. By Theorem 3(1), $q = 2^m$ ($m \ge 3$) and there exists $u \in \mathbb{F}_{2^m} \setminus \{0, 1\}$ satisfying (i)–(iii). By Theorem 3(2), $0 = P_k(u) = P_t(u)^{2^a}$ in $\mathbb{F}_{2^m}$, hence $P_t(u) = 0$. Since $u \ne 0$, dividing by $u^{v_u(P_t)}$ yields $\widetilde{P}_t(u) = 0$. Therefore the minimal polynomial $f_u(X) \in \mathbb{F}_2[X]$ of $u$ over $\mathbb{F}_2$ divides $\widetilde{P}_t(X)$. By Lemma 5.1, $\deg f_u = [\mathbb{F}_2(u) : \mathbb{F}_2] = m$. Because $\widetilde{P}_t \in \mathbb{F}_2[u]$ is a nonzero polynomial of degree at most $\lfloor (t - 3)/6 \rfloor$ (Theorem 3(4)), it has only finitely many irreducible factors, every irreducible factor has degree $m \le \lfloor (t - 3)/6 \rfloor$, and hence $q = 2^m \le 2^{\lfloor (t - 3)/6 \rfloor}$.

**(2) & (3)** By part (1), for any non-power-of-$2$ Sidon integer $k = 2^a t$, the complete list of candidate Singer orders $q$ across **all** prime powers is determined by factoring the finite polynomial $\widetilde{P}_t(u)$ in $\mathbb{F}_2[u]$ and testing each irreducible factor $f(u)$ of degree $m \ge 3$ for conditions (i) and (ii) of Theorem 3(1) (note that Galois conjugates of $u$ over $\mathbb{F}_2$ yield isomorphic extensions and identical Singer embeddability).

- In `verify_all.py`, exact distinct-degree factorization of $\widetilde{P}_t(u)$ over $\mathbb{F}_2$ confirms that for all $17$ odd parts in (2), every irreducible factor has degree $\le 2$, so no $m \ge 3$ exists.
- For all $48$ non-power-of-$2$ Sidon integers $k \in [13, 65]$, every degree $d \ge 3$ appearing in the distinct-degree factorization of the squarefree radical of $\widetilde{P}_t(u)$ occurs with multiplicity $1$ (a unique irreducible factor $f$ of degree $d$). Testing exact irreducibility of $X^3 + uX + u$ in $\mathbb{F}_{2^d}[X]$ (squarefree in char $2$, so irreducible iff $X^{2^d} \ne X$ and $X^{2^{3d}} = X$ in $\mathbb{F}_{2^d}[X]/(X^3 + uX + u)$) and exact projective order $v = 4^d + 2^d + 1$ eliminates every candidate factor except:
  - $k = 37$: $f(u) = u^3 + u^2 + 1$ ($q = 8, v = 73$);
  - $k = 55$: $f(u) = u^3 + u^2 + 1$ ($q = 8, v = 73$) and $f(u) = u^5 + u^4 + u^3 + u^2 + 1$ ($q = 32, v = 1057$);
  - $k = 59$: $f(u) = u^9 + u^8 + u^5 + u + 1$ ($q = 512, v = 262{,}657$).
- Moreover, for $k = 59$, clearing denominators in $f(x^3/(x + 1)) = 0$ gives the explicit degree-$27$ polynomial
  $$M(z) = z^{27} + z^{25} + z^{24} + z^{19} + z^{15} + z^{11} + z^9 + z^8 + z^3 + z + 1 \in \mathbb{F}_2[z].$$
  In `verify_independent.py`, without using $P_k(u)$ or $u$, Rabin's irreducibility test verifies that $M(z)$ is irreducible over $\mathbb{F}_2$, direct exponentiation verifies that $z$ has exact projective order $v = 262{,}657$ (prime) in $\mathbb{F}_{2^{27}}^\times / \mathbb{F}_{512}^\times$, and direct Frobenius trace computation confirms $\operatorname{Tr}_{\mathbb{F}_{2^{27}}/\mathbb{F}_{512}}(z^j) = 0$ for $j \in \{1, 2, 4, 8, 59\}$ while $\operatorname{Tr}(1) = 1 \ne 0$. $\square$

---

## 6. What Is Computational vs. Proved by Hand, Credits, and Limits

- **Proved entirely by hand (all orders $q$):** Lemma 1.1, Lemma 1.2 (Baer–Hall–Alexeev–Mixon $2$-invariance plus direct exclusion of $q \in \{2, 4, 6\}$), Theorem 1 (dichotomy, exact $|d - c| \le 8$ threshold, sharpness at $|d - c| = 9$), Theorem 2 (infinite high-weight forbidden family $k_{3s} = (4^{3s} - 1)/3$), Theorem 3 (exact $\mathbb{F}_2[u]$ criterion, squaring law, exact degree law, valuation bound), Lemma 5.1 (order-pinning $m = d$), Lemma 5.2 (Cauchy–Schwarz residue bound and existence of unit dilates), and Theorem 4(1) (universal finiteness dichotomy and effective bound $q \le 2^{\lfloor(t-3)/6\rfloor}$, plus the $t \le 19$ subcase of Theorem 4(2)).
- **Certified by exact finite computation (pure Python 3 stdlib, `< 0.2 s` total):** The $q = 16$ sharpness witness $k = 91$ in Theorem 2(3), the $\mathbb{F}_2[u]$ factorizations for $t \in \{23, 25, 29, 31, 49, 57, 61, 121\}$ in Theorem 4(2), and the complete classification of $13 \le k \le 65$ in Theorem 4(3) (with independent brute-force affine-copy verification for all Singer sets of odd orders $q \le 11$ and even orders $q \le 64$, plus an independent $\mathbb{F}_{2^{27}}$ certificate for $k = 59, q = 512$).
- **Credits:** Baer (1946) for finite projective plane polarities; Hall (1947) for the original disproof of Problem #707; Singer (1938) for Singer difference sets; Alexeev and Mixon (2025, arXiv:2510.19804) for the polarity proof of $2B = B$ and the forbidden set $\{1, 2, 4, 8, 13\}$; and prior MathMining partials on #707 (`r4lnh3`, `6iqfuf`, `vkptv9`), all of which study $4$-element Sidon sets (zero overlap with our $5$-element $\{1, 2, 4, 8, k\}$ theorems).
- **Limits and open questions:** Theorems 1 and 2 hold for **all** cyclic projective planes (Desarguesian or not), whereas Theorems 3 and 4 apply specifically to **Singer** (Desarguesian) perfect difference sets; extending finiteness of admissible orders for non-power-of-$2$ $k$ to hypothetical non-Desarguesian cyclic projective planes remains open (and closely tied to the prime-power conjecture for cyclic planes).

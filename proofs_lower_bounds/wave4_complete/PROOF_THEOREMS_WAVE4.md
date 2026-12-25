# Wave 4 Lower-Bound Proof Theorems & Machine-Certified Records

This document gives complete, self-contained mathematical proofs for the **3 Wave 4 theorem families** establishing **126 net-new world records** (**22 brand-new exact covering numbers** and **104 strictly improved lower bounds**, including **86 multi-jumps** $\ge +2$, up to $+21$ on $C(41,24,8): 224 \to 245$) across all six dimensions $t \in \{3,4,5,6,7,8\}$, strictly beyond:
- the frozen March 1, 2026 La Jolla Covering Repository (`ljcr_coverdata_2026.json`),
- Alfonso Gippini Requeijo's preprint `arXiv:2610.31696` (25 settled $b \le 10$ values + full Schönheim/monotonicity closure),
- our **Wave 2 Complete Bundle** (62 net-new records, 14 exact optima), and
- our **Wave 3 Complete Bundle** (31 net-new records, 6 exact optima).

Together, **Waves 2 + 3 + 4** establish **219 net-new world records** and **42 brand-new exact covering numbers**.

---

## 0. Dual Hypergraph Framework & Exact 64-Bit Integer Certification

For any covering design $(V, \mathcal{B})$ with $|V|=v$, $|\mathcal{B}|=b$, uniform block size $k$, and strength $t$, define the dual complement hypergraph $H = ([b], \mathcal{E})$ with ground set $[b] = \{0, \dots, b-1\}$ and $v$ hyperedges $e_x = \{i \in [b] : x \notin B_i\}$ ($x \in V$). Then:
1. Every vertex $i \in [b]$ has degree $d(i) = v - k$ in $H$ (equivalently, $\sum_{x \in V} \mathbf{1}_{i \notin e_x} = k$).
2. No $t$ hyperedges cover $[b]$: $|e_{x_1} \cup \dots \cup e_{x_t}| \le b - 1$.
3. By standard point-deletion recursion, for every $1 \le j < t$, $|e_{x_1} \cup \dots \cup e_{x_j}| \le r_j := b - C(v-j, k-j, t-j)$.
4. **Exact Linear-Programming Duality Bound**: Let $\mathcal{F}$ be the set of distinct hyperedges appearing in $H$ (together with singletons $\{i\}$). If there exist nonnegative integer dual weights $W \in \mathbb{Z}_{\ge 0}^b$ with $S = \sum_{i=0}^{b-1} W_i > 0$ such that $P \cdot (S - W(e)) > Q \cdot S \iff P \cdot W(e) < (P - Q) \cdot S$ for every singleton $\{i\}$ and every $e \in \mathcal{F}$, then summing $W([b] \setminus e_x)$ over all $x \in V$ yields $S \cdot k = \sum_{x \in V} (S - W(e_x)) > \frac{Q}{P} S \cdot v$, forcing $v / k < P / Q$.

Every branch-and-bound pruning decision in `src/prove_b10_t3_exact.cpp` and `src/prove_b12_t3_exact.cpp` is certified solely by **exact 64-bit integer inequalities** $P \cdot W(e) < (P - Q) \cdot S$ (floating-point Multiplicative Weights Updates are used strictly as an untrusted hint generator whose rounded integer vector $W \in \mathbb{Z}_{\ge 0}^b$ is checked in exact 64-bit integer arithmetic with zero rounding tolerance). Both source files begin with an inline **Audit Guide** documenting why their seed cases are 100% exhaustive; as multi-threaded provers, reported node counts (and survivor output ordering if any) should be assumed able to vary with thread count, scheduling, compiler, and `libm`, whereas mathematical soundness and the certified `0`-survivor verdicts are strictly invariant.

---

## 1. Self-Contained Small-$b$ Sublemmas (Verified via Exact Bron–Kerbosch)

### Sublemma 1 ($b'=4, t'=2, \max|E| \le 2, r_2 \le 3$)
> Every compatible dual hypergraph on $[4]$ with $\max|E| \le 2$ and pairwise union $|E_1 \cup E_2| \le 3$ satisfies $\mathrm{LP}(H) \le \frac{5}{3}$, attained sharply by $C(5,3,2)=4$.
> Consequently, whenever $(v-1)/(k-1) > \frac{5}{3}$, we have $C(v-1, k-1, 2) \ge 5$, forcing $r_1 \le b - 5$.

*Proof*: On $[4]$, there are $\binom{4}{2} = 6$ pairs; exact Bron–Kerbosch enumeration (`verify_all_wave4.py`, Check 1) finds all **8** maximal pairwise-compatible hypergraphs, and exact rational dual verification confirms $\max \mathrm{LP} = \frac{5}{3}$ (achieved by $K_3 + K_1$, dual $W=(1,1,1,2)$). Sharpness is witnessed by `positive_controls/positive_control_C_5_3_2_b4.txt` ($C(5,3,2)=4$, $v/k = 5/3$). $\square$

### Sublemma 2 ($b'=5, t'=2, \max|E| \le 3, r_2 \le 4$)
> Every compatible dual hypergraph on $[5]$ with $\max|E| \le 3$ and pairwise union $|E_1 \cup E_2| \le 4$ satisfies $\mathrm{LP}(H) \le \frac{9}{5}$, attained sharply by $C(9,5,2)=5$.
> Consequently, whenever $(v-1)/(k-1) > \frac{9}{5}$, we have $C(v-1, k-1, 2) \ge 6$, forcing $r_1 \le b - 6$.

*Proof*: On $[5]$, there are $\binom{5}{3} + \binom{5}{2} = 20$ edges of sizes $\{2,3\}$; exact Bron–Kerbosch enumeration (`verify_all_wave4.py`, Check 1) finds all **76** maximal pairwise-compatible hypergraphs, and exact rational dual verification confirms $\max \mathrm{LP} = \frac{9}{5}$ (achieved by $\{1,3,4\}, \{2,3,4\}$ plus compatible pairs). Sharpness is witnessed by `positive_controls/positive_control_C_9_5_2_b5.txt` ($C(9,5,2)=5$, $v/k = 9/5$). $\square$

---

## 2. Theorem W4-1: Complete Resolution of $b = 10, t = 3$ above $1.699$ (+77 Net-New Records, +17 Exact Optima)

### Statement
> Let $v > k \ge 3$ satisfy $1000\,v > 1699\,k$ and $3(v-1) > 5(k-1)$. Then $C(v, k, 3) \ge 11$.

### Proof
Suppose for contradiction that $C(v,k,3) \le 10$ ($b = 10$).
1. Since $3(v-1) > 5(k-1)$, Sublemma 1 gives $C(v-1,k-1,2) \ge 5$, so $r_1 = \max|E| \le 10 - 5 = 5$.
2. Since $v > k$, $C(v-2,k-2,1) = \lceil(v-2)/(k-2)\rceil \ge 2$, so $r_2 \le 10 - 2 = 8$, which forces every pair of 5-sets to satisfy $|E_1 \cap E_2| \ge 5 + 5 - 8 = 2$. Moreover $r_3 \le 9$ ($t = 3$).
3. Exhaustive $S_{10}$ symmetry decomposition on the family of 5-sets in $H$:
   - **No 5-sets** ($\max|E| \le 4$): Uniform dual $W = (1^{10})$ gives $\mathrm{LP} \le \frac{10}{6} = \frac{5}{3} = 1.6667 < 1.699$.
   - **Star** (all 5-sets share a common vertex, WLOG $0$): Either a unique 5-set (`Star_1`), or two 5-sets realizing $m = \min|E_i \cap E_j| \in \{4, 3, 2\}$ (`Star_m4`, `Star_m3`, `Star_m2`) — **4 exact cases**.
   - **Non-Star** (no vertex lies in all 5-sets): Pick $(E_1, E_2)$ realizing $m = \min|E_i \cap E_j| \in \{4, 3, 2\}$, let $I_{12} = E_1 \cap E_2$, and pick $E_3$ minimizing $a = |E_3 \cap I_{12}| < m$. Exact orbit enumeration (`verify_all_wave4.py`, Check 1) confirms there are exactly **9 Non-Star orbits** (`NS_m4` [1], `NS_m3_a/b/c` [3], `NS_m2_a/b/c/d/e` [5]), with every candidate 5-set obeying $|E \cap I_{12}| \ge a$.
4. Running `src/prove_b10_t3_exact.cpp` at $P/Q = 1699/1000$ (`logs/run_b10_t3_1699.log`) refutes all **13 exhaustive seed cases** in **33.791 seconds**:
   - **Total nodes**: `25,054,733` | **Dual prunes**: `18,070,207` | **Fallbacks (`fb`)**: `0` | **Survivors**: `0` (`survivors/surv_b10_t3_1699.txt` empty).

### Impact & Positive Controls
- **17 Brand-New Exact Optima** (including 30-year-old 1996 open $C(19,11,3)=11$): $C(19,11,3)=C(24,14,3)=C(26,15,3)=C(28,16,3)=C(29,17,3)=C(31,18,3)=C(33,19,3)=C(34,20,3)=C(35,20,3)=C(36,21,3)=C(37,21,3)=C(38,22,3)=C(40,23,3)=C(41,24,3)=C(42,24,3)=C(43,25,3)=C(44,25,3)=11$.
- **60 Additional Cascade Records** across $t \in \{4,5,6,7,8\}$ $\implies$ **+77 net-new world records** total from W4-1.
- **Infinite Families**: $C(7m, 4m, 3) \ge 11$, $C(12m, 7m, 3) \ge 11$, $C(17m, 10m, 3) \ge 11$ ($\forall m \ge 2$), plus point blow-up exact families $C(vm, km, 3) = 11$ ($\forall m \ge 1$) for all 17 exact optima above.
- **Positive Control**: `positive_controls/positive_control_C_10_6_3_b10.txt` ($2 K_5^{(4)}$ complement construction achieving $C(10,6,3)=10$ at $v/k = 5/3 = 1.6667$, double-verified 120/120 3-sets covered; global LP optimality on the open gap $(5/3, 1699/1000)$ is not claimed). $\square$

---

## 3. Theorem W4-2: Exact Resolution of $b = 12, t = 3$ above $1.874$ (+48 Net-New Records, +4 Exact Optima)

### Statement
> Let $v > k \ge 3$ satisfy $1000\,v > 1874\,k$ and $5(v-1) > 9(k-1)$. Then $C(v, k, 3) \ge 13$.

### Proof
Suppose for contradiction that $C(v,k,3) \le 12$ ($b = 12$).
1. Since $5(v-1) > 9(k-1)$, Sublemma 2 gives $C(v-1,k-1,2) \ge 6$, so $r_1 = \max|E| \le 12 - 6 = 6$.
2. Since $v > k$, $C(v-2,k-2,1) \ge 2$, so $r_2 \le 12 - 2 = 10$, forcing every pair of 6-sets to satisfy $|E_1 \cap E_2| \ge 6 + 6 - 10 = 2$. Also $r_3 \le 11$ ($t = 3$).
3. Exhaustive $S_{12}$ symmetry decomposition on the family of 6-sets in $H$:
   - **No 6-sets** ($\max|E| \le 5$): Uniform dual $W = (1^{12})$ gives $\mathrm{LP} \le \frac{12}{7} = 1.7143 < \frac{11}{6} < 1.874$.
   - **Star** (all 6-sets share a common vertex, WLOG $0$): Dual $W = (0, 1^{11})$ gives $S = 11$ and $W(e) \le 5$ for every 6-set containing $0$ and every $\le 5$-set, so $\mathrm{LP} \le \frac{11}{6} = 1.833333 < 1.874$ (**1-line elimination!**).
   - **Non-Star**: Pick $(E_1, E_2)$ realizing $m = \min|E_i \cap E_j| \in \{5, 4, 3, 2\}$, let $I_{12} = E_1 \cap E_2$, and pick $E_3$ minimizing $a = |E_3 \cap I_{12}| < m$. Exact orbit enumeration (`verify_all_wave4.py`, Check 1) confirms there are exactly **18 Non-Star orbits** (`m5_a` [1], `m4_a/b/c` [3], `m3_a..g` [7], `m2_a..g` [7]), with every candidate 6-set obeying $|E \cap I_{12}| \ge a$. Moreover, at any search node where all chosen 6-sets still share a vertex $u$, the certified Star($u$) dual $W_u=0, W_{j \ne u}=1$ immediately branches solely on candidate 6-sets missing $u$.
4. Running `src/prove_b12_t3_exact.cpp` certifies three progressively tighter thresholds, all with `fb=0` and `survivors=0`:
   - `1900 / 1000` (`logs/run_b12_t3_1900.log`): `136.786s`, `36,249,945` nodes, `fb=0`, `survivors=0` (+15 cells).
   - `1880 / 1000` (`logs/run_b12_t3_1880.log`): `401.386s`, `141,435,437` nodes, `fb=0`, `survivors=0` (+39 cells, +1 exact).
   - **`1874 / 1000`** (`logs/run_b12_t3_1874.log`): **`638.139s`**, **`230,030,895` nodes**, `180,781,917` exact dual prunes, **`fb=0`**, **`survivors=0`** (`survivors/surv_b12_t3_1874.txt` empty).

### Impact & Positive Controls
- **4 Brand-New Exact Optima**: $C(30, 16, 3) = C(34, 18, 3) = C(45, 24, 3) = C(47, 25, 3) = 13$ (yielding infinite exact families $C(30m, 16m, 3) = C(34m, 18m, 3) = C(45m, 24m, 3) = C(47m, 25m, 3) = 13$ for all $m \ge 1$ via point blow-up).
- **8 Additional Direct Lower Bounds + 36 Cascade Records** across $t \in \{3..8\}$ (including jumps up to $+21$ on $C(41,24,8): 224 \to 245$ and $+20$ on $C(43,25,8): 228 \to 248$) $\implies$ **+48 net-new world records** total from W4-2.
- **Infinite Families**: $C(15m, 8m, 3) \ge 13$, $C(17m, 9m, 3) \ge 13$, $C(19m, 10m, 3) \ge 13$, $C(47m, 25m, 3) \ge 13$ ($\forall m \ge 2$).
- **Positive Controls**: Paley $2$-$(11,5,2)$ biplane (`positive_controls/positive_control_C_11_6_3_b11.txt`, $C(11,6,3)=11$) and its $2\times$ blow-up (`positive_controls/positive_control_C_22_12_3_b11.txt`, $C(22,12,3)=11$), both at $v/k = 11/6 = 1.833333$ (double-verified 165/165 and 1,540/1,540 3-sets covered; global LP optimality on the open gap $(11/6, 1874/1000)$ is not claimed). $\square$

---

## 4. Theorem W4-3: Exact Determination $C(29, 24, 7) = 15$ (17-Year-Old Open Optimum at $t = 7$)

### Statement
> $C(29, 24, 7) = 15$ (closing the 2009 open gap $[14, 15]$, and independently re-proving $C(30,25,8) \ge \lceil 30 \cdot 15 / 25 \rceil = 18$ in one line).

### Proof
The upper bound $C(29,24,7) \le 15$ is established in LJCR (2009). Suppose for contradiction that $C(29,24,7) \le 14$ ($b = 14, v = 29, k = 24, t = 7$, uniform dual degree $\deg(i) = v - k = 5$, **odd**).

1. **Self-Contained Union Bounds** ($r_j \le 14 - C(29-j, 24-j, 7-j)$):
   - Schönheim recursion immediately yields $C(23,18,1)=2$, $C(24,19,2)\ge 3$, $C(25,20,3)\ge 4$, $C(26,21,4)\ge 5$.
   - For $C(27,22,5) \ge 8$: at $b'=7$, $r_1' \le 7 - 5 = 2$ and $r_2' \le 7 - 4 = 3$ ($\nu \le 1$). Exact Tutte–Berge duality on $[7]$ with $\nu \le 1$ gives $\max \mathrm{LP} \le \frac{11}{9} < \frac{27}{22}$.
   - For $C(28,23,6) \ge 11$: at $b'=10$, $r_1' \le 10 - 8 = 2$ and $r_4' \le 10 - 3 = 7$ ($\nu \le 3$). Among all **7** Tutte–Berge maximal types of $\mathrm{TB}(10,3)$ (verified in `verify_all_wave4.py`, Check 4), **6/7** have exact rational $\mathrm{LP} < \frac{28}{23}$, and the sole survivor $s=0, (3,3,3,1)$ has slack $11 \cdot 23 - 9 \cdot 28 = 1 < 3$, impossible because each of the 3 odd $K_3$ cliques has odd degree sum $3 \times 5 = 15$ requiring at least 1 weight-1 edge each.
   - Hence $r_1 \le 3, r_2 \le 6, r_3 \le 9, r_4 \le 10, r_5 \le 11, r_6 \le 12, r_7 \le 13$.

2. **Partition by maximum number $d$ of pairwise-disjoint 3-sets in $H$**:
   - **$d \ge 4$**: Four disjoint 3-sets cover $12 > r_4 = 10$, impossible.
   - **$d = 0$** (no 3-sets): $\mathrm{LP} \le \frac{14}{12} = \frac{7}{6} < \frac{29}{24}$, impossible.
   - **$d = 1$** (all 3-sets pairwise intersecting):
     - *Star* (all 3-sets hit vertex $0$): $W = (0, 1^{13}) \implies \mathrm{LP} \le \frac{13}{11} < \frac{29}{24}$.
     - *All pairs intersect in $\ge 2$* ($K_4^{(3)}$): $W = (1^4, 2^{10}) \implies \mathrm{LP} \le \frac{24}{20} = \frac{6}{5} < \frac{29}{24}$.
     - *Non-Star with $|E_1 \cap E_2| = 1$*: WLOG $E_1=\{0,1,2\}$, $E_2=\{0,3,4\}$, and some 3-set $E_3$ misses $0$ and hits both $E_1\setminus\{0\}$ and $E_2\setminus\{0\}$. Let $U = E_1 \cup E_2 \cup E_3$ ($|U| \in \{5, 6\}$). Since $E_1 \cap E_2 \cap E_3 = \emptyset$, every 3-set in $H$ hits $U$ in $\ge 2$ vertices.
       - If $|U| = 5$ (WLOG $E_3=\{1,2,3\}$): $W = (1^5, 2^9)$ has $S = 23$, every edge has $\mathrm{comp}_W \ge 19$, and $E_1, E_2, E_3$ each have $\mathrm{comp}_W = 20$ ($+1$ extra each), giving $23 \cdot 24 = 552 < 19 \cdot 29 + 3 = 554$, contradiction.
       - If $|U| = 6$ (WLOG $E_3=\{1,3,5\}$, $R = \{6,\dots,13\}$): every 3-set hitting $R$ has the form $p \cup \{r\}$ with $p \in \mathcal{H}_2 = \{\{0,1\},\{0,3\},\{0,5\},\{1,3\},\{1,4\},\{2,3\}\}$. Let $H_R \subseteq \mathcal{H}_2$ be the pairs appearing with some $r \in R$.
         - If all 3-sets lie in $\le 7$ vertices ($U \cup \{r_0\}$): $W = (2^7, 3^7) \implies \mathrm{LP} \le \frac{35}{29} < \frac{29}{24}$ ($840 < 841$).
         - Otherwise 3-sets hit $\ge 2$ distinct vertices of $R$:
           - If $H_R$ contains two disjoint pairs of $\mathcal{H}_2$, both must share the same $r_0 = 6$. Up to $S_3$ symmetry of the net graph $\mathcal{H}_2$, two non-isomorphic disjoint-pair types arise: (i) two pendant edges (WLOG $\{0,5\}, \{1,4\}$), which forces every 3-set hitting $R\setminus\{6\}$ to be $\{0,1,r\}$ and every 3-set in $U\cup\{6\}$ to hit $\{0,1\}$, whence $W = (2^2, 3^5, 4^7) \implies \mathrm{LP} \le \frac{47}{39} < \frac{29}{24}$; or (ii) one triangle edge and one pendant edge (WLOG $\{0,1\}, \{2,3\}$), which forces every 3-set hitting $R\setminus\{6\}$ to lie in $\{\{0,3,r\}, \{1,3,r\}\}$: if only one pair (say $\{0,3\}$) appears on $R\setminus\{6\}$ then the same dual $W=(2^2,3^5,4^7)$ gives $\mathrm{LP} \le \frac{47}{39} < \frac{29}{24}$, while if both appear then every 3-set in $U\cup\{6\}$ missing $3$ contains $\{0,1\}$, so $W_3 = 0, W_0 = W_1 = 1, W_{\text{rest}} = 2$ gives $\mathrm{LP} \le \frac{24}{20} = \frac{6}{5} < \frac{29}{24}$.
           - If $H_R = \{\{0,1\},\{0,3\},\{1,3\}\}$ (triangle), every 3-set in $H$ hits $\{0,1,3\}$ in $\ge 2$, so $W = (1^3, 2^{11}) \implies \mathrm{LP} \le \frac{25}{21} < \frac{29}{24}$.
           - If $H_R$ is a star at $0$ with $|H_R| \ge 2$ (containing $\{0,x\}, \{0,y\}$), every 3-set missing $0$ contains $\{x,y\}$, so $W_0=0, W_x=W_y=1, W_{\text{rest}}=2 \implies \mathrm{LP} \le \frac{24}{20} = \frac{6}{5} < \frac{29}{24}$.
           - If $|H_R| = 1$ (WLOG $H_R = \{\{0,1\}\}$), every 3-set in $U$ hits $\{0,1\}$, so $W = (2^2, 3^4, 4^8) \implies \mathrm{LP} \le \frac{48}{40} = \frac{6}{5} < \frac{29}{24}$.
   - **$d = 3$** (disjoint 3-sets $E_1, E_2, E_3$, $R = [14]\setminus(E_1\cup E_2\cup E_3)$ of size 5):
     Any pair inside $R$ together with $E_1, E_2, E_3$ gives 4 edges covering $11 > r_4 = 10$, so $G[R]$ is edgeless ($\nu = 0$). Dual $W = (0^9, 1^5)$ gives $S = 5$, $\mathrm{comp}_W \ge 4$, and slack $5 \cdot 24 - (4 \cdot 29 + 3) = 1$: thus $H$ consists of $E_1, E_2, E_3$, 5 isolated groups $u_1, \dots, u_5$ of 5 points each (every point carrying $\le 2$ vertices of $E_1\cup E_2\cup E_3$), plus exactly **1** extra weight-0 point $Q \subseteq E_1 \cup E_2 \cup E_3$ ($|Q| \le 3$).
     Exact profile DP (`verify_all_wave4.py`, Check 4) proves that remaining degree $(4,4,4)$ on a 3-set $E_i$ cannot avoid being covered by 5 points (one per group $u_1,\dots,u_5$). Hence $Q$ must hit all three of $E_1, E_2, E_3$ once each, leaving $(3,4,4)$ on each $E_i$. Every $(3,4,4)$ realization uses exactly 2 of the 5 bins (loads $(6,5)$ [4 concrete realizations] or $(7,4)$ [1 realization]), and all 5 realizations always cover the two non-$Q$ vertices of $E_i$. For $(E_2, E_3)$ under the 7-point cover $E_1 + Q + (1\text{ pt per bin } u_1..u_5)$: 0 shared bins immediately covers $[14]$; 2 shared bins requires $11+11=22 > 20$ capacity; 1 shared bin yields **0 survivors** across all exact slot packings.
   - **$d = 2$** (disjoint 3-sets $E_1, E_2$, no 3-set in $R = [14]\setminus(E_1\cup E_2)$ of size 8):
     Three disjoint pairs in $R$ with $E_1, E_2$ cover $12 > r_5 = 11$, so $\nu(G[R]) \le 2$. Among all 4 Tutte–Berge classes of $\mathrm{TB}(8,2)$, three have negative forced-edge slack; only $K_3 + K_3 + K_1 + K_1$ ($S=10, \mathrm{mc}=8$) survives with $\text{slack} = 4$. Since $\deg(i) = 5$ is odd, each $K_3$ clique $C_1, C_2$ has odd weight-1 count $n_1(C_i) \in \{1, 3\}$, and $2 n_0' + n_1(C_1) + n_1(C_2) = 4$ leaves only two subcases:
     - **Case 2B** ($n_1=(3,1), n_0'=0$, no extra point $Q$): Both $E_1$ and $E_2$ have remaining degrees $(4,4,4)$. Across the three weight-1 degree splits of $C_1$ (`3a`, `3b`, `3c`), exact profile DP proves `3a` is infeasible (`[]`), `3b` forces $\ge 7$ incidences per $E_i$ in $C_1$ ($2 \cdot 7 = 14 > 12$), and `3c` forces $\ge 12$ ($2 \cdot 12 = 24 > 12$), contradiction.
     - **Case 2A** ($n_1=(1,1), n_0'=1$, 1 extra point $Q \subseteq E_1 \cup E_2$): Exact profile DP proves $(4,4,4)$ is infeasible on $C_1 + C_2 + u_1 + u_2$, so $Q$ must hit both $E_1$ and $E_2$ (WLOG $(|Q \cap E_1|, |Q \cap E_2|) \in \{(1,1), (1,2)\}$, leaving $(3,4,4)+(3,4,4)$ [18 concrete realizations each] or $(3,4,4)+(3,3,4)$ [18 vs 70 realizations]). Checking all exact slot packings against the 7-point cover $Q + 2(C_1) + 2(C_2) + 1(u_1) + 1(u_2)$ yields **0 survivors** for both Subcase A1 and Subcase A2.

All cases yield contradictions, proving $C(29,24,7) \ge 15$ and hence $C(29,24,7) = 15$. Positive controls below $29/24$ are witnessed by `positive_controls/positive_control_C_12_10_7_b12.txt` ($4 K_3^{(2)}$, $C(12,10,7)=12$) and `positive_controls/positive_control_C_24_20_7_b12.txt` ($C(24,20,7)=12$, 346,104/346,104 7-sets covered, $v/k = 6/5 = 1.2000$). Note also that LJCR's known $C(23,19,7) = 14$ ($23/19 = 1.2105 > 29/24 = 1.2083$) demonstrates that $C(29,24,7) = 15$ strictly breaks past the fractional LP barrier via odd-degree parity and exact slot-packing obstructions. $\square$

# A height comparison for adjacent even kites

**PC-4688. Proposed computer-assisted proof.** Let $U=a/b$ and $V=p/q$ be reduced, strictly between zero and one, with $ab,pq$ even, $b<q$ and $s=bp-aq=\pm1$. Write $P_A$ for the closed region in the question, with the original common lattice coordinates and the specified nearest lift. Then
$$P_U\subsetneq P_V.$$

The question appears in [Schwartz, *Outer Billiards on Kites*, p. 14, Fig. 1.5](https://www.math.brown.edu/reschwar/Papers/kite.pdf) and [the Luminy notes, Fig. 4.4](https://www.math.brown.edu/reschwar/MathNotes/luminy.pdf). All chapter and theorem references below are to the linked book. We use the full arithmetic graph. Its other components can cross the old boundary as the parameter changes, so comparing just the local edge directions would require care. The invariant compared here is the signed height of the full graph on each side of every diagonal. Sections 4 and 5 have two independent checks. The integer programs test the stated implications. The Lean appendix gives a direct proof, with kernel evaluation for the bounded parent denominators.

## 1. Current and sectors

Temporarily take $A=a/b$. Use the oriented graph of (2.9)–(2.10). The offset $1/b$ in the physical first coordinate is equivalent to $0^+$ by the convention there. Lift increments have coordinates in $\{-1,0,1\}$. The embedding theorem (2.4) and Lemma 2.5 give disjoint embedded polygons, with isolated vertices and any retraced edges irrelevant to the oriented current. Reversing the tangency convention reverses the arrows and leaves the regions unchanged. We use the arrows with $(-1,1)\to(0,0)\to(1,1)$.

Assign height zero below the baseline, increasing by one from right to left across an arrow. This is well defined since finite closed test curves have zero total flux by conservation at the lattice vertices. Only finitely many edges meet any compact set. The fundamental polygon has height 0 immediately outside and 1 immediately inside. Indeed the exterior at the origin connects downwards to the empty half-plane, and each of its two narrow collars is connected and meets no other graph component by local finiteness and disjointness.

Split each unit square by both diagonals. Denote the four open triangles by L, B, T, R according to their incident side. Use side adjacency, including across a square side. The connected inner collar of the polygon can be traversed through positive triangles from the L triangle of the square at $(0,0)$, perturbing the path off vertices of this subdivision. This assertion includes arbitrarily small neighborhoods on the inside at polygon vertices. It suffices to show that every such triangle is positive also for $V$. In fact an exterior collar of the second polygon has height zero for $V$, and thus cannot enter the first inner collar. More explicitly, take the first collar open with constant height 1. Its open intersection with the second exterior collar would contain an open triangle fragment. The second boundary cannot meet that first collar either, since it is approached by its exterior collar. The first inner collar therefore lies inside the second polygon, as it does near the common origin. Taking limits and using that the exterior of a Jordan polygon is connected to infinity gives the asserted inclusion.

## 2. Summing returns

Use the following integer functions on all of $\mathbb Z$.
$$\lambda=1+A,\qquad N(i)=\lfloor\lambda i\rfloor,\qquad e(i)=(-1)^{N(i)},\qquad S(i)-S(i-1)=e(i),\quad S(0)=0.$$
Write $I(t)=\max\{i:N(i)\le t\}$. Successive increments of $N$ are 1 or 2.

At column $m$ put $c=\{Am\}+0^+$. For a vertex $(m,l)$ above the baseline put $Z=\lfloor Am\rfloor+l\ge0$. The two arrows viewed outward from the vertex (forward and inverse) are obtained from the two physical signs. Reflection conjugates return to inverse. By (6.1), (6.5) and §6.6 index the tests by $j=2Z+d$, $d=0,1$, physical second coordinate $(2d-1)(-1)^Z$. A rightward step contributes $(-1)^{N(m)+j}$ to upward height change on the line just right of column $m$, positive for the forward arrow. Define
$$h=\lfloor(c+j)/\lambda\rfloor,\quad y=c+j-\lambda h,\quad
x=(y+2Ah-1)\bmod\lambda,\quad u=x+y-c-A.$$

Here are the rightward tests in the Master Picture notation. The appendix derives them directly from the two-step first return, including the nearest lift. They can also be read from the 14 vertex lists of §6.7 by taking the indicated hulls, with the reflection (6.16) for $d=0$. Number the lists from 1. Strict inequalities suffice because of the positive infinitesimal.

| $d$ | lists | step | condition |
|---|---|---|---|
|1|1|$(1,1)$|$x<1,\ y<A,\ -1<u<0$|
|1|11,12|$(1,0)$|$x>1$ and either $y<1,\ u>1$ or $u<0$|
|0|2|$(1,-1)$|$x>1,\ y<1,\ c+A>1,\ 0<u<1$|
|0|3|$(1,1)$|$x<1,\ y<A,\ c+A<1,\ u>0$|
|0|8|$(1,0)$|$x>1,\ c+A<1,\ u<1$|
|0|9|$(1,0)$|$u<-1$|
|0|10|$(1,0)$|$x<1,\ y<A,\ c+A>1,\ u>0$|

Thus a rightward test succeeds precisely when $y<1$, at least one of $y<A,x>1$ holds, and $\lfloor u\rfloor\equiv j\bmod 2$. In particular for each $h\ge0$ only the first integer $j$ in its block can contribute. This first integer and its associated indices are
$$r=m-h,\qquad j=N(m)-N(r),\quad z=I(N(r)+2h),\quad w=z-h.$$
Indeed $y=\{\lambda r\}+0^+$ and $x=\lambda(z+1)-N(r)-1-2h+0^+$. Substituting gives
$$
\begin{aligned}
A_*&=[N(r)-N(r-1)=2]=[y<A],\\
B_*&=[N(z+1)-N(r)-2h=2]=[x>1],\\
C_*&=[N(m+1)-N(m)=2]=[c+A>1],\\
f&=\lfloor u\rfloor=N(w)-2N(r)-2h+N(m).
\end{aligned}
$$
The parity test is $N(w)\equiv N(r)\bmod 2$ and the signed contribution if successful is $e(r)$.

**Telescoping.** As $h$ goes to $h+1$, the argument of $I$ defining $z$ increases by $2-(N(r)-N(r-1))$. Thus $z$ stays fixed exactly when $A_*$ or $B_*$ holds. In that case the change of
$$\Phi=S(m)+S(z)-S(r)-S(w)$$
is $e(r)+e(w)$, twice the contribution. Otherwise $z$ increases by one, $w$ stays fixed and $e(z+1)=-e(r)$, so the change is zero. Initially $\Phi=0$. This proves the sum formula for any number of completed tests, counting blocks by their first index.

## 3. Reading a square

For the square with lower left corner $(m,n)$ use $Z=\lfloor Am\rfloor+n$. For $Z<-1$ all heights vanish, since every corner is below the baseline. For $Z\ge-1$ compute three events, $k=0,1,2$, by
$$t_k=2m-2n-N(m)-k,\qquad r_k=I(t_k),\quad h_k=m-r_k,\quad
z_k=I(N(r_k)+2h_k),\quad w_k=z_k-h_k.$$
Unsubscripted indices now mean event 2. On L we have passed the tests through $j=2Z+1$ on a vertical cut infinitesimally right of $m$. Event 2 locates the first block starting at or after $2Z+2$, since $t_k=N(m)-(2Z+k)$. Hence twice the L height is $\Phi$.

Let $d_k$ be zero unless $N(r_k)=t_k$ and the respective condition below holds, using that event's indices. In the indicated case let $d_k=e(r_k)$.
$$
\begin{array}{c|l}
0&\neg B_*,\ A_*,\ f\ge0,\ \neg C_*\\
1&\neg B_*,\ A_*,\ f=-1\\
2&B_*,\ f=0,\ C_*
\end{array}
$$
These are the contributions of the up-diagonal starting at $(m,n)$ for tests 0 and 1, and the down-diagonal from $(m,n+1)$ for test 2. At $Z=-1$ tests 0 and 1 are absent and these formulas still give zero. For $k=1$ an exact hit has $r_k=m+1$ with increment 1. For $k=0$ it has either $r_k=m+1$ with $C_*$ true, or $r_k=m+2$ with last increment 1. The four doubled heights are consequently
$$ (L,B,T,R)=(\Phi,\ \Phi-2(d_0+d_1),\ \Phi+2d_2,\ \Phi-2(d_0+d_1)+2d_2). $$
Here and below values denoted by side letters are doubled. These formulas are implemented directly in **small.py** and in relative coordinates in **model.py**.

## 4. Confinement by four inequalities

Let $D$ be the integer in $(0,2b)$ with $(a+b)D\equiv-1\bmod 2b$. It exists and is odd by coprimality and evenness of $ab$. Define
$$K=z-m=w-r,\qquad T_0=r+z+1=2m-h+K+1.$$
Call a square admissible if $Z\ge-1$ and
$$0\le h<2b,\qquad 0\le K<b,\qquad D-2b\le T_0<D.$$
In general $0\le K\le h$ for $Z\ge-1$, by the increments of $N$. The origin square has $h=1,K=0,T_0=0$.

**Wall lemma.** If two squares share a side, both triangles incident to this side have positive height and the first square is admissible, then the second is admissible.

Here is the finite proof and its reduction to linear arithmetic. A positive neighbor also has $Z'\ge-1$. The following encoding will be used again for comparison. It permits extra configurations. Only coverage of every actual configuration is needed.

* At the four anchors $r,m,z,w$ store residues $x_i=(a+b)i-bN(i)$ in $[0,b)$. Put $P=N(r)\bmod2$, $F=t_2-N(r)$, $E=N(r)+2h-N(z)$, $G=N(m)+N(w)-N(r)-N(z)$. The first three are bits and $bG=x_r+x_z-x_m-x_w$, so $|G|\le1$.
* Store normalized values of $N$ at those anchors, respectively $P,P+F,P-E,P-E-F+G$. Each differs from the true value by an even integer. Indeed $N(m)+t_2$ is even. The normalized values preserve the combination defining $G$, set the old $h$ to zero in the event tests, and give the old threshold $P+F$. At offset $k$ from anchor $i$ add $k+\lfloor(x_i+ka)/b\rfloor$. The floor after $k$ ranges between $\min(0,k)$ and $\max(0,k)$. This is a finite disjunction of linear inequalities, implemented in Model.n. Anchors are labels even if two actual indices coincide.
* For a displacement $(d_x,d_y)$, let $M$ be the normalized value at $m+d_x$. For event $k$ the normalized threshold is
$$2P+2F+2d_x-2d_y-M+2-k.$$
Write $u,v$ for the offsets of the new $r_k,z_k$ from the original $r,z$. The offset of $w_k$ is $v+u-d_x$ and the change of $h$ is $d_x-u$. The two maxima defining the event are enforced by inequalities at the candidate and its successor. The normalized test for $z_k$ uses the normalized $N(r_k)+2(d_x-u)$ as threshold. In the formula for $f$ the same change $d_x-u$ replaces $h_k$. These substitutions follow by subtraction of the anchor equations. Each prefix change is summed over the finite interval between the two indices. Model.cell returns changes relative to the old L value, with the requested diagonal contributions. A side requiring only one diagonal can omit the other.
* For the unchanged word $N$, put $c_0=2d_x-2d_y+2-k$. The shift $u$ lies between the minimum and the maximum of $0,c_0-d_x,c_0-2d_x$. This follows because $I$ increases by zero or one per step. The shift of the second threshold is $2d_x-t$ with $t=2u-(N(r+u)-N(r))$ between $0$ and $u$ in either order. Thus $v$ is between $0$ and $2d_x-t$. If $u$ is in $[l,H]$ containing zero, one can use $[\min(0,2d_x-H),\max(0,2d_x-l)]$ for $v$, and $[l+\min(0,2d_x)-d_x,H+\max(0,2d_x)-d_x]$ for $v+u-d_x$. This last bound uses $u-t$ between $0$ and $u$. For event 2 and the four neighbor displacements these imply $|\Delta T_0|\le3$, $\Delta K\le2$, $\Delta h\le2$.

To recover the absolute L value near an exit, use the symmetries
$$ S(i+2b)=S(i),\qquad S(i+b)=S(b)-S(i),\qquad S(C-1-i)=S(i) $$
for $C=D$ or $D-2b$. The first two follow from $e(i+b)=-e(i)$. The third follows from $e(C-i)=-e(i)$ by differencing and evaluating at the fixed index $(C-1)/2$. In fact $N(C-i)+N(i)$ is odd and $x_{C-i}+x_i=b-1$. Write $J(i,d)=S(i-d)-S(i)$. Each possible exit uses one of these identities.

| exit | old position | $\Phi$ |
|---|---|---|
|upper $T_0$|$T_0=D+d$, $d=-1,-2,-3$|$-J(z,d)-J(m,d)$|
|lower $T_0$|$T_0=D-2b+d$, $d=0,1,2$|$-J(z,d)-J(m,d)$|
|width|$K=b-d$, $d=1,2$|$-J(m,d)+J(r,d)$|
|height|$h=2b-d$, $d=1,2$|$J(r,d)+J(w,d)$|

For example $C-r=z+1-d$ and $C-w=m+1-d$ in the first two rows. The routine refl applies the residue and parity identities to these reflected indices. In the last two rows trans uses equal residues with opposite parity after translation by $b$ or equal parity after $2b$. For each row, offset and direction **wall.py** imposes the exit inequality on the neighbor and strict positivity of both incident values. All 40 quantifier-free linear integer queries are unsatisfiable. This proves the lemma. In particular, every positive triangle reachable as in Section 1 belongs to an admissible square.

## 5. The Farey comparison

**Comparison lemma.** Every positive triangle of an admissible $U$ square has at least as much height for $V$.

Use primes for the word of $V$. By the determinant condition $D\equiv s(q-b)\bmod 2b$, since $p+q-a-b$ is even. Hence when $q<3b$, $q=b+D$ for $s=1$ and $q=3b-D$ for $s=-1$.

First, if $h=0$, then $Z=-1$, $F=E=K=0$ and positivity requires $P=0$ by Section 3. Here $-b\le m<b$, and $m=-b$ is excluded by parity. Thus $N'(m)=N(m)$ by the Farey property below. If $h>0$ then $Z\ge0$. Throughout the box $|m|<2b$, hence $|N'(m)-N(m)|\le1$ since $q\ge3$. Consequently $Z'\ge-1$ in all required applications.

### The changed indices

A floor changes only where an integer lies between the two products with the index, including the larger endpoint and excluding the smaller. For $J=|i|>0$, each such integer in absolute value determines a fraction between $(a+b)/b$ and $(p+q)/q$. The column vectors $(b,a+b),(q,p+q)$ form an integral basis. The vector with first coordinate $J$ and second coordinate the integer in absolute value has nonnegative integral coordinates in this basis by the slope inequalities. Thus for $si<0$ we have $J=ub+vq$ with $u\ge1,v\ge0$ (the $U$ endpoint is included), and for $si>0$ we have $u\ge0,v\ge1$. Conversely each such combination gives a change with the stated endpoint convention.

Assume $b\ge20$. We need only indices in $[r-6,z+6]$. From the box,
$$2r\ge D-5b+1,\qquad 2z\le D+3b-4.$$
Thus $|i|<3b$ and on the side $si>0$ also $|i|<\min(2q,q+b)$ by the formula for $q$ above. The complete list of possible changes is therefore as follows, keeping just the entries in the interval. Residues and signs are obtained by substituting $bp-aq=s$ and using both odd sums.

| index $i$ | $N'(i)-N(i)$ | $(e'(i)-e(i))/2$ | $x_i$ |
|---|---|---|---|
|$-sb$|$-1$|$+1$|0|
|$-2sb$|$-1$|$-1$|0|
|$-s(b+q)$|$-1$|$-1$|1|
|$sq$|$+1$|$-1$|$b-1$|

In particular a prefix change at an anchor is the sum of the signed jumps of $e$ up to that anchor, up to a constant common to all four prefixes. The constant cancels. This computes the change of $\Phi$ with fixed anchors.

### Finite check for arbitrary large denominators

**compare.py** applies the preceding table in Model.cell at the same square. For the new word the offset $u$ is between $-2$ and $4-k$. Indeed the threshold shifts by $2-k$ and a correction of at most one for $N'(m)$, and the word itself changes by at most one. For the second inverse, change the argument by $-t$ as above with $d_x=0$, then allow one unit for the word at $r+u$ and one for the inverse word. Thus for $l=-2,H=4-k$ we may take $-H-2\le v\le-l+2$ and $l-2\le v+u\le H+2$. This is a bound on the sum using $u-t$ as before. These inverse bounds can be applied by testing the endpoints of the proposed interval against the old threshold, so only the local change table is needed. Even including the predecessor and successor tests, the used offsets lie in $[-6,6]$. The additional increment inequalities on the new word express its increments of 1 or 2.

For each determinant sign the program asks for any strict decrease of any of the four sector values, adding the fixed-anchor prefix correction to the new relative values. Both queries are unsatisfiable. This stronger test even allows nonpositive sectors in squares with $h>0$.

### Small denominators

For $2\le b<20$, **small.py** evaluates Section 3 directly. It loops over $-2b\le m\le2b$ and $-1\le Z<2b$, sufficient since $2Z+2\le N(m)-N(r)\le2h$. For either sign the solutions in $q$ have a unique admissible residue modulo $2b$ by the condition on $D$ (equivalently integrate $p=(aq+s)/b$ and require opposite parity). For $q\ge6b$ the resulting word on the whole required interval is independent of $q$ for fixed sign. Indeed $|i|< 5b/2+6<6b$ there, so only multiples of $b$ can contribute changes and their changes are fixed. Equivalently the same inverse bounds follow from the uniform one-unit perturbation on that interval. One representative at or above $6b$ suffices. The check covers 78 parents, 546 child representatives and 103096 square comparisons without a violation. This completes the comparison lemma and hence proves inclusion.

## 6. Why equality is impossible

The fundamental polygon for $U$ passes through
$$ (a,j),\qquad j=\left\lfloor a+\frac{b^2-a^2}{2b}\right\rfloor . $$
Here we use the Hexagrid Theorem (3.1), as in the even-case argument of Lemma 3.5. For clarity, the wall through the origin has direction $W$ from (3.2). In the strip $0\le Ux+y<a+b$ its noninitial door is the tip $(1+U)W=(a,a+(b^2-a^2)/(2b))$ from (3.1), on the sides of the arithmetic kite. Its second coordinate is neither integral nor half-integral since $b\nmid a^2$. This is the door of the wall above zero, with the origin crossing at its bottom corner. The polygon crosses at the origin, must recross this line and cannot cross the floor above it. By the door rule the recrossing contains the displayed vertex. This argument also works at $a=1$ since no estimate of the physical excursion is needed.

Compare the L sector of the square based at this vertex. Put $B_0=\lfloor a^2/b\rfloor$ and write $2j=2a+b-B_0-\ell$ where $\ell=1$ or $2$ by nonintegrality. The integer $N(a)=a+B_0$ is even for $\ell=1$ and odd for $\ell=2$. Both words have this value at $a$ since $a<b$. Thus $t_2=-(a+b)+\ell-2$. Writing $c_0=a+b$, the indices from Section 3 are

| word | condition | $(r,w,z)$ |
|---|---|---|
|$U$|$\ell=1$|$(-b-1,-a-1,b)$|
|$U$|$\ell=2$|$(-b,-a,b)$|
|$V$|$s=-1$|same indices as $U$|
|$V$|$s=1$|$(-b,-a-1,b-1)$|

Indeed $N'(\pm b)$ are the floors of $\pm(c_0+s/q)$. For the negative sign $N'(-b-1)=-c_0-2$ since $p>1$ (otherwise $q=b+1$, $a=1$ and both denominators would have to be even), and $N'(b+1)\ge c_0+1$. For the positive sign $N'(-b)=-c_0-1$ and $N'(-b+1)=-c_0+1$. In both positive-sign cases the threshold for $z$ is $c_0-1$. These give the table by the two inverse tests.

For $0<i<b$, $e(-i)=-e(i)$ and both signs agree with the primed word. Hence $S(a)-S(-a-1)=1$ and $S(a)-S(-a)=1+e(a)$ for either word. Also $S(b-1)-S(-b)=1$ for either word. For $U$ both endpoint signs at $\pm b$ equal $-1$. For $V$ the sign at $-sb$ equals $+1$ and the sign at $sb$ equals $-1$. Substitution gives $\Phi_U=0$, $\Phi_V=2$ in every row. If the polygons were identical, the two collar heights at the common vertex would agree in each sector arbitrarily close to it. This contradicts the L values. Thus the inclusion is proper.

## Verification boundary

The Lean proof of the wall and comparison lemmas uses Std. The additional integer programs use Z3 without a timeout. They provide independent computational checks. The separate reflection regression tests finitely many orbits. Failure to obtain an unsatisfiable result aborts the corresponding solver program. The argument for the physical return below avoids the Master Picture description. The planar and door arguments still require expert review.

### Direct calculation of the physical return

Here is an independent derivation of the partition used in Section 2. It also fixes the choice of nearest lift. It uses only integer arithmetic. The positive infinitesimal from that section is implemented by the odd first coordinate in the calculation below.

Multiply both physical coordinates by $b$. Every state under consideration has the form $(2t+1,b(2k+1))$ with $t,k$ integers. Use $(t,k)$ as its coordinates and $J(t,k)=(t,-1-k)$ for reflection in the horizontal axis. The return section is $t\ge0$ and $k=-1$ or $0$. Define

$$
L_k=\min(-ak,bk),\qquad R_k=\max(a(k+1),-b(k+1)).
$$

The following table follows by putting all three other vertices strictly to the right of the directed tangent from the state to the chosen vertex. For example, at the north vertex the two adjacent vertices require $2t+1<2bk$ and $2t+1<-2ak$. These imply the test at the opposite vertex. The odd first coordinate excludes equality. [Orientation](Orientation.lean) checks every vertex and uniqueness using all three determinants.

| condition | vertex | next pair |
|---|---|---|
| $t<L_k$ | N | $(-1-t,-k)$ |
| $t\ge R_k$ | S | $(-1-t,-2-k)$ |
| $L_k\le t<R_k$, $k\ge0$ | E | $(a-1-t,-1-k)$ |
| $L_k\le t<R_k$, $k<0$ | W | $(-b-1-t,-1-k)$ |

Write $B$ for this reflection map. Direct substitution gives $BJB=J$. On the section set $Z=\lfloor t/b\rfloor$, $c=t-bZ$, $d=(Z+k+1)\bmod 2$, $j=2Z+d$, $K=Z+d-1$ and $w=c+bj=t+b(K+1)$. This parametrizes the section by all integers $w\ge0$. Indeed for $j=\lfloor w/b\rfloor$ and $Z=\lfloor j/2\rfloor$ the inverse is $(w-b(j-Z),(j-Z)\bmod 2-1)$. The involution $J$ adds $b$ to $w$ for even $j$ and subtracts $b$ for odd $j$.

Write $M=a+b$, $h=\lfloor w/M\rfloor$, $y=w-hM$, $x=(y+2ha-b)\bmod M$. The first return to the section under $B$ itself takes an odd number of steps and sends $w$ to the point obtained by applying $J$ to the decoding of

$$
v=hM+M-1-x.
$$

To see this, ascend from the point representing $w$ by pairs SN until the height index is $K$, then by pairs SW until it is $h$. We have $k\le K$, $k\equiv K$ modulo two, $bK\le t<b(K+2)$ and $K\le h$. Before each SN pair, at index $i\le K-2$, the unchanged first index is at least $b(i+2)$. Before each SW pair, at index $K\le i<h$, the current first index $t+bK-bi$ lies between $a(i+1)$ inclusive and $b(i+2)$ exclusive. These are exactly sufficient for the stated pairs by the table. The only ascent step ending at height index zero from below by SW has negative first index. All intermediate states miss the section. The last pair of coordinates is $(T,h)$ with $T=y+ah-b$.

Make the corresponding ascent starting at the point for $v$, to $(V,h)$. Both $T,V$ lie in $[ah-b,a(h+1))$, and $T+V=a-1+D M$ for some integer $D$, by the formula for $x$. These inequalities give $D\ge-1$. If $D\ge0$, connect $(T,h)$ to $J(V,h)$ by $D$ pairs EW and a final E. For each remaining pair, the current first index $T'$ satisfies $T'+V=a-1+D'M$ for $D'\ge1$. This implies $T'\ge M-ah$ and the table gives EW, decreasing $T'$ by $M$. A pair can occur only when $h>0$. At the last E one has $T'=a-1-V\ge-ah$. If $D=-1$ then $T+V=-b-1$ and both are negative. The table gives $B(J(V,h))=(T,h)$ by W. The reversed second ascent therefore overlaps the first by one edge at the join. Omit that repeated edge when joining the two paths. The reversibility identity gives the rest of the path. In either case the count is odd and there is no intermediate section hit. See [Ascent](Ascent.lean), [Middle](Middle.lean), [OddReturn](OddReturn.lean) and [FirstReturn](FirstReturn.lean). Two such trips therefore give exactly the first return for $B^2$.

For clarity, write $\sigma=1$ if $\lfloor v/b\rfloor$ is even and $\sigma=-1$ otherwise. The input to the second trip is $v+\sigma b$. Let $r$ be the change in its block number from $h$. Its output before the final $J$ is

$$
w'=w+la+(2r-\sigma+l)b.
$$

Here $r,l$ are uniquely determined by requiring the following two integers to lie in $[0,M)$,

$$
M-1-x+\sigma b-rM,\qquad y-\sigma b-r(a-b)+lM.
$$

The first is the new input residue. Adding the two expressions and $2(h+r)a-b+1$ gives a multiple of $M$, which proves the second is the output residue. In particular for $\sigma=1$ we have $r=1$ if $x<b$, and $r=0$ otherwise. In the first case $l=1$ exactly for $y<a$, in the second exactly for $y<b$. Otherwise $l=0$. For $\sigma=-1$, $r=-1$ if $x\ge a$ and $r=0$ otherwise. Then $l$ is zero or minus one. Since $v=(j+1)b-1-(x+y-c-a)$, the positive sign criterion is exactly the parity test in Section 2.

Set $f=\lfloor(c+la)/b\rfloor$, $j'=j+2r-\sigma+l+f$. Decoding $w'$ and applying $J$ gives lattice increment

$$
(l,\ \lfloor j'/2\rfloor-\lfloor j/2\rfloor-f).
$$

Both coordinates are in $[-1,1]$ by the preceding cases. For $l=1$ the second coordinate is $1$ precisely when $x<b$, $y<a$ and either $j$ is odd or $c+a<b$. It is $-1$ precisely when $x\ge b$, $y<b$, $j$ is even and $c+a\ge b$. These are the diagonal tests of Section 3 after applying the parity rule. The determinant gives an integral inverse for the two columns of the adjacent pair. Hence alternative lifts differ by $w_0(b,-a)$ with $w_0$ integral, and the second physical coordinate forces $w_0$ even. For a nonzero difference the alternative first increment has magnitude at least $2b-1\ge3$. This proves strict uniqueness of the nearest lift. The same argument applies to the child using the reversed pair.

### What the formal proof covers

[PhysicalMoves](PhysicalMoves.lean) defines a move by existence of a trajectory using the supporting vertex, a least positive even return time, and minimization of squared lattice distance over all lifts. [Reversal](Reversal.lean) and [PhysicalGraph](PhysicalGraph.lean) identify the two tests at each lattice vertex with the forward and reversed incoming arrows. [RayCut](RayCut.lean) counts intersections below a sample point by their signed direction. Left endpoints are indexed by $j$ and the two parities enumerate both directions once. For a right-to-left edge the same intersection test is made from its left endpoint with reversed slope and negative weight. At a sample $(X,Y)/8$ relative to a square, the inequality is $8n'+d_y X<8n+Y$ with $n'$ the left endpoint row. The four sample numerators are $(1,4),(4,1),(4,7),(7,4)$. The result stabilizes once the upper cutoff exceeds $2Z+2$. [PhysicalHeights](PhysicalHeights.lean) proves the equality with all four formulas for these signed rays. The proof includes absent tests at $Z=-1$ and the empty range below it.

[ChangeTable](ChangeTable.lean) and [FareyPrefix](FareyPrefix.lean) prove the four changed-index cases, signs and fixed-anchor correction. [DoorSeparation](DoorSeparation.lean) and the theorem **physical_door** give the two different ray counts at the proposed door for every input pair, without a geometric assumption. [BoxModel](BoxModel.lean), [LocalEvents](LocalEvents.lean), [ChildEvents](ChildEvents.lean) and [WallIdentities](WallIdentities.lean) establish the anchor bounds, local inverse ranges and wall identities. [TailReduction](TailReduction.lean) proves that for a fixed parent and determinant sign, any two children with denominator at least $6b$ give identical four ray counts in every admissible square.

[AnchorFrame](AnchorFrame.lean) keeps the four anchor labels separate and derives the even subtractions in the normalized words. [EventCertificate](EventCertificate.lean) proves both directions of the two inverse tests in relative coordinates. [RelativeCell](RelativeCell.lean) reconstructs the four signed counts from the normalized prefix differences and local diagonals, given any offsets satisfying those tests. [ComparisonInput](ComparisonInput.lean) proves that the old word and its four-index modification give the two physical height vectors with the stated constant correction when the parent denominator is at least 20 and the old square is admissible and lit. [ExitCases](ExitCases.lean) reduces every exit to the specified width, height or mirror cases. [Origin](Origin.lean) derives the two incident arrows and the doubled initial height of 2. [Conservation](Conservation.lean) proves one incoming and one outgoing edge at every eligible vertex, with no incident edges below the baseline.

[Representative](Representative.lean) constructs an adjacent child of the same determinant sign and with the same mirror index below denominator $8b$. [SmallGrid](SmallGrid.lean) proves that a successful finite grid evaluation for that representative suffices for the physical comparison on the entire admissible box.

### A direct proof of the wall lemma

We record how the new argument avoids the solver. Write $t=t_2$, $g=N(r)+2h$, $F=t-N(r)$, $E=g-N(z)$, $J=N(z+1)-g$. The first two differences are bits. They agree modulo two with $N(m)-N(r)$ and $N(z)-N(r)$ respectively. $J$ is 1 or 2. Primes in this paragraph refer to a neighboring square. The inverse bounds follow by testing a candidate index and its successor in each increasing word.

* Move left. Put $u=r-r'$ and $v=z-z'$. Then $0\le u\le1$, $0\le v\le2$, and the changes of $(T_0,K,h)$ are $(-u-v,1-v,-1+u)$. When $u=1$, $F=0$ and the backward increment at $m$ is 1. When $v=2$, $E=0$ and the backward increment at $z$ is 1. Also $v=0$ forces $u=1$. At a crossing $T'_0<C\le T_0$ for either mirror $C$, write $d=T_0-C$. At $d=0$ reflection gives $\Phi=0$. At $d=1$ it gives $E=1$, so $v\ne2$ and $u=1$. The resulting sum $e(z)+e(m)$ vanishes. At $d=2$ the two pairs of opposite signs cancel separately. A width crossing has $K=b$ or $K=b-1,v=0$. In the second case $F=0$ and the translated sum is $e(m)-e(r)=0$. The exact width and height walls give zero by periodicity. In all cases the right square's L sector has height zero. See [HorizontalWall](HorizontalWall.lean).
* Move up. Put $u=r-r'$ and $v=z'-z$. Here $1\le u\le2$, $0\le v\le u$, and the changes are $(-u+v,v,u)$. If $u=2$, then $F=0$ and the backward increment at $r$ is 1. At a mirror crossing $d=0$ gives $\Phi=0$ and odd $J$ by reflection. At $d=1$ one needs $u=2$, giving $F=0$ and, by reflection, $E=1$, $J=1$, $\Phi=0$. At a width crossing put $i=b-K$. Then $i\le N(z+i)-g\le u$ and the middle quantity has parity $1-F$. Thus $i=2$ is impossible and $i=1$ forces $F=0$, $J=1$, $\Phi=0$. In all these cases the lower T sector vanishes. At a height crossing one lands at $h'=2b$. Overshooting would require $u=2$ and $r-1=m-2b$, contradicting the backward increment and parity. Now $r'=m-2b$, $F'=0$ and $\Phi'=0$. Of the upper square's first two tests only test 0 could have an exact hit preceded by an increment of 2. That hit forces $C_*$ by periodicity, excluding the rising diagonal. The upper B sector vanishes. See [VerticalMirror](VerticalMirror.lean) and [VerticalHeight](VerticalHeight.lean).

Positivity implies the baseline bound on either side. [WallLemma](WallLemma.lean) therefore proves equivalence of admissibility across every positive crossing. [Collar](Collar.lean) defines the actual triangle adjacency and proves confinement by induction on paths.

### Direct Farey comparison

For $b<20$, [BatchProof](BatchProof.lean) and [SmallComparison](SmallComparison.lean) certify all representatives, using the tail reduction above. The generator proposes lists. Lean checks both signs at every denominator below $8b$, including coverage for empty lists, and evaluates the eight bands of squares for each of the 171 positive pairs $a<b<20$ using kernel reduction. No Python result enters the theorem.

Now suppose $b\ge20$. Use primes for the child. Let $c=-sb$, $d=-2sb$, $j=-s(b+q)$ and $f=sq$. Put $H(i)=[i\ge c]-[i\ge d]-[i\ge j]-[i\ge f]$ and $L_0=H(m)+H(z)-H(r)-H(w)$. At fixed anchors the change of potential is $2L_0$. All the bounds below on this step function follow from the box inequalities, $K\le h$, and the two alternatives for $q$ in Section 5. [Budget](Budget.lean), [TopBudget](TopBudget.lean) and [LowerBudget](LowerBudget.lean) check the order cases by integer arithmetic.

**L.** First change the second inverse to $I'(g)$, keeping $r$ fixed. Its displacement is at most one. A loss of two can occur only at $z+1\in\{d,j\}$. Next put $x=I'(t)$ and use $N'(x)+2(m-x)$ for the second inverse. The additional loss is at most two, and requires $r\in\{d,j,f\}$ or $r+1=c\ne m$. For example, advancing $r$ by one decreases the second threshold by one. If the second index also retreats, the two signs cancel. Otherwise a loss requires a positive new sign at the advanced index. Finally replacing $t$ by the child threshold costs at most two and only at $m=c$. The sum of these three indicators is bounded by $L_0$ except for the simultaneous contact $r=-q,z+1=b,s=-1$. At contact the first two moves together have no loss. Indeed $N'(z+1)=g$, and the new second index is $z+1$ whether the first stays fixed or retreats. The two relevant new signs at $z+1,r$ are $+1,-1$. See [Contact](Contact.lean), [RLoss](RLoss.lean), [MLoss](MLoss.lean) and [BigLeft](BigLeft.lean).

**T.** Write $x,y$ for the actual child anchors from now on. A nonzero down-diagonal requires
$$N(r)=t,\quad J=2,\quad N(m+1)=N(m)+2,\quad N(w)=2N(r)+2h-N(m).$$
Its sign is $e(m)$. If $m=c$, the sign changes from negative to positive and cannot hurt. Otherwise $N(m)$ is fixed. Only the loss of an old positive hit or acquisition of a new negative hit needs compensation. In the first case $x=r$ or $r-1$. In the second case $x=r$ or $r+1$. [TopOld](TopOld.lean) and [TopNew](TopNew.lean) enumerate the possible second thresholds using the increments on either side of an edit. [TopGain](TopGain.lean) and [TopTransfer](TopTransfer.lean) prove in each case that the hit persists or the L value gains at least two. [BigTop](BigTop.lean) combines the inequalities.

**B and R.** Write $U_*=d_0+d_1$. A contributing event must have first index $r+1$ with preceding increment 2. Its second index is then $z$. In particular [BottomHit](BottomHit.lean) reduces the entire rising test to
$$N(r+1)=N(r)+2,\quad J=1,\quad
N(w+1)+N(m)=2N(r)+2h+2-F,\quad
(F=1\ \mathrm{or}\ N(m+1)=N(m)+1).$$
The sign is $e(r)$. The equality for $F=0$ uses the bound of one on the floor discrepancy of two pairs with the same sum. This criterion excludes simultaneous nonzero diagonal contributions in the two directions.

Only an increase in $U_*$ remains to consider. An old negative or new positive hit is necessary. [LowerX](LowerX.lean) shows that either $x=r$ with unchanged word value, or one of $r,r+1$ is $c$, $x$ is that index, and the signs at $r,x$ are respectively negative and positive. In the unchanged case [LowerSame](LowerSame.lean) compares the rising tests at equal anchors and [LowerY](LowerY.lean) treats $y=z\pm1$. In the changed case the new second threshold is $g-1$, so $y=z$ or $z-1$. If both rising tests held with opposite signs, the required change at $w+1$ in the advancing case would force $z=m$ and $y=m-1$, impossible. [LowerShift](LowerShift.lean) also accounts for simultaneous edits via the double contribution to $L_0$. [LowerResult](LowerResult.lean) concludes that an increase is exactly one, the down-diagonal does not decrease and the L value gains at least two. This gives both remaining sectors.

[LargeComparison](LargeComparison.lean) joins the two denominator ranges. [PositiveInclusion](PositiveInclusion.lean) proves **positive_path_inclusion** from the original arithmetic hypotheses. Every triangle reached from the specified origin triangle by a positive path for the parent has a positive path for the child, with at least the old height. The proof does not invoke the external integer programs.

**Remaining formal boundary.** This result concerns triangles and signed physical ray counts. Identifying the inner collar of the embedded origin polygon, placing the door on that component, and proving proper inclusion of the closed planar regions still require the geometric arguments of Sections 1 and 6. Neither the path theorem nor the two door counts alone prove the original conclusion in Lean.

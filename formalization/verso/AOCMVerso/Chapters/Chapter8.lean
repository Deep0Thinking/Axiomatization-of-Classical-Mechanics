import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "8. Identification in Particle Systems" =>
%%%
tag := "chapter-8"
file := "chapter-8"
htmlSplit := .never
number := false
%%%

# Mass ratios from particle histories
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "8.1" "Balance operator of a particle history" "paper-8-1"
Let $`I\subseteq\mathbb R` be a nonempty open interval,
$`N,d\in\mathbb N_{\geq1}`, and $`\gamma\in C^2(I,(\mathbb R^d)^N)`. The
_balance operator of $`\gamma`_ is the linear map


$$`B_\gamma:\mathbb R^N\longrightarrow
C^0\!\left(I,\mathbb R^d\times\Lambda^2(\mathbb R^d)\right),`




$$`B_\gamma(\mu)(t):=
\left(\sum_{i=1}^N\mu_i\ddot\gamma_i(t),\;
\sum_{i=1}^N\mu_i\gamma_i(t)\wedge\ddot\gamma_i(t)\right).`



:::aocm_links
[Paper, p. 48](/../output/pdf/aocm.pdf#page=48) · {bpref "lean:AOCM.Particles.balanceOperator"}[`Particles.balanceOperator`]
:::
::::

:::aocm_block "Remark" "" "" ""
The history, clock, spatial units, Cartesian description, and particle
labels are fixed. The unknowns are the positive constant masses
satisfying both balance equations.
:::

:::aocm_block "Remark" "" "" ""
The balance kernel records the simultaneous zero-resultant and
zero-torque equations from Theorems [7.7](/chapter-7/#paper-7-7)
and [7.12](/chapter-7/#paper-7-12). Membership tests those equations;
it does not establish the assumed interaction conditions or recover
an interaction decomposition. The
[balanced-resultants example](/chapter-8/#paper-8-ex4)
illustrates this distinction.
:::

::::aocm_block "Proposition" "8.2" "Mass-ratio identification: balance-kernel criterion" "paper-8-2"
Let $`I\subseteq\mathbb R` be a nonempty open interval,
$`N,d\in\mathbb N_{\geq1}`, $`\gamma\in C^2(I,(\mathbb R^d)^N)`, and
$`m\in(0,\infty)^N` satisfy $`B_\gamma(m)=0`. Then


$$`\ker B_\gamma\cap(0,\infty)^N=\{\lambda m:\lambda>0\}
\quad\Longleftrightarrow\quad
\dim\ker B_\gamma=1
\quad\Longleftrightarrow\quad
\operatorname{rank}B_\gamma=N-1.`



:::aocm_links
[Paper, p. 49](/../output/pdf/aocm.pdf#page=49) · {bpref "lean:AOCM.Particles.positive_balance_kernel_iff"}[`Particles.positive_balance_kernel_iff`] · {bpref "lean:AOCM.Particles.balance_kernel_rank_iff"}[`Particles.balance_kernel_rank_iff`]
:::
::::

:::aocm_proof
If $`\dim\ker B_\gamma=1`, then $`\ker B_\gamma=\mathbb R m`;
its positive vectors are precisely the positive multiples of $`m`.
If $`\dim\ker B_\gamma>1`, choose
$`h\in\ker B_\gamma\setminus\mathbb R m`. For sufficiently small
nonzero $`\varepsilon`, every coordinate of $`m+\varepsilon h`
is positive. This vector lies in $`\ker B_\gamma` and is not
proportional to $`m`. Rank–nullity gives the last equivalence.
:::

:::aocm_block "Remark" "" "" ""
This is the linear-algebra form of Simon's mass-uniqueness question
([Simon 1947](/references/#cite-simon1947), Section II, Definition 3 and Theorems I and I\,a).
His three-dimensional formulation uses both balance equations, and
Theorem I\,a treats positive masses. The criterion identifies mass
ratios among vectors satisfying those equations; it does not establish
compatibility with a separately prescribed interaction law.
:::

::::aocm_block "Example" "" "A two-particle history determines a mass ratio" "paper-8-ex1"
Let $`N=2`, $`d=1`, and
$`\gamma:\mathbb R\to\mathbb R^2`, $`\gamma(t)=(t^2,-t^2/2)`. Then


$$`B_\gamma(\mu)(t)=(2\mu_1-\mu_2,0),\qquad
\ker B_\gamma\cap(0,\infty)^2
=\{\lambda(1,2):\lambda>0\}.`


Thus the balance equations determine $`m_2/m_1=2`.
For each $`\lambda>0`, the particle model on
$`D=\mathbb R\times T\mathbb R^2` with masses $`(\lambda,2\lambda)`,
$`f_{12}(z)=2\lambda`, $`f_{21}(z)=-2\lambda`, and zero
external forces realizes this history. Centrality is automatic in
one spatial dimension.

:::aocm_links
[Paper, p. 49](/../output/pdf/aocm.pdf#page=49) · {bpref "lean:AOCM.Particles.Examples.two_particle_mass_ratio"}[`Particles.Examples.two_particle_mass_ratio`]
:::
::::

::::aocm_block "Example" "" "An unaccelerated particle leaves a mass ratio free" "paper-8-ex2"
Let $`N=3`, $`d=1`, and
$`\gamma:\mathbb R\to\mathbb R^3`, $`\gamma(t)=(t^2,-t^2,0)`. Then


$$`B_\gamma(\mu)(t)=(2\mu_1-2\mu_2,0),\qquad
\ker B_\gamma\cap(0,\infty)^3
=\{(\lambda,\lambda,\nu):\lambda,\nu>0\}.`


The ratio $`m_1/m_2=1` is fixed; $`m_3/m_1` is unrestricted.
Every displayed mass vector is realized on
$`D=\mathbb R\times T\mathbb R^3` by zero external forces,
$`f_{12}(z)=2\lambda`, $`f_{21}(z)=-2\lambda`, and all other
pair forces zero.

:::aocm_links
[Paper, p. 49](/../output/pdf/aocm.pdf#page=49) · {bpref "lean:AOCM.Particles.Examples.third_mass_free"}[`Particles.Examples.third_mass_free`]
:::
::::

# Spring parameters from histories
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "8.3" "Hooke's law: two-particle spring model" "paper-8-3"
Fix $`\ell,m_1,m_2,k>0`, and put


$$`Q=\mathbb R^2,\qquad
D:=\{(t,(q,v_q))\in\mathbb R\times TQ:q_1<q_2\}.`


The _two-particle spring model with rest length $`\ell`_
$`\mathcal M_{F,m_1,m_2,k}` is the Newtonian particle model of
Definition [7.1](/chapter-7/#paper-7-1) with $`N=2`, $`d=1`, masses
$`m_1,m_2`, domain $`D`, and resultant forces


$$`f_1\bigl((t,(q,v_q))\bigr):=k(q_2-q_1-\ell),\qquad
f_2:=-f_1.`



:::aocm_links
[Paper, p. 49](/../output/pdf/aocm.pdf#page=49) · {bpref "lean:AOCM.Particles.Spring.domain"}[`Particles.Spring.domain`] · {bpref "lean:AOCM.Particles.Spring.mechanicalModel"}[`Particles.Spring.mechanicalModel`] · {bpref "lean:AOCM.Particles.Spring.ordered_open"}[`Particles.Spring.ordered_open`] · {bpref "lean:AOCM.Particles.Spring.forceValue_regular"}[`Particles.Spring.forceValue_regular`]
:::
::::

:::aocm_proof
The set $`D` is nonempty and open. Both forces are smooth, so these
data satisfy Definition [7.1](/chapter-7/#paper-7-1).
:::

::::aocm_block "Proposition" "8.4" "Mechanical-energy conservation (two-particle spring)" "paper-8-4"
Fix $`\ell,m_1,m_2,k>0`, and let $`\mathcal M_{F,m_1,m_2,k}` be the
[two-particle spring model](/chapter-8/#paper-8-3) with rest length $`\ell`.
Write $`D` for its evolution domain and define


$$`E:D\to\mathbb R,\qquad E\bigl((t,(q,v_q))\bigr)
:=\frac12\bigl(m_1v_1^2+m_2v_2^2+k(q_2-q_1-\ell)^2\bigr).`


For every nonempty open interval $`I\subseteq\mathbb R` and every
$`\gamma\in\operatorname{Mot}_{\mathcal M_{F,m_1,m_2,k}}(I)`,
$`E\circ\ell_\gamma` is constant on $`I`.

:::aocm_links
[Paper, p. 50](/../output/pdf/aocm.pdf#page=50) · {bpref "lean:AOCM.Particles.Spring.potential_identity"}[`Particles.Spring.potential_identity`] · {bpref "lean:AOCM.Particles.Spring.energy_conserved"}[`Particles.Spring.energy_conserved`]
:::
::::

:::aocm_proof
Let $`F` be the model's force law, $`Q=\mathbb R^2`, and


$$`U_k:\mathbb R\times Q\to\mathbb R,\qquad U_k((t,q)):=\frac{k}{2}(q_2-q_1-\ell)^2.`


For $`z=(t,(q,v_q))\in D` and $`w\in T_qQ`, differentiation gives


$$`d_QU_k((t,q))[w]
 =k(q_2-q_1-\ell)(w_2-w_1)=-F((t,(q,v_q)))[w].`


Thus $`(U_k,0)` is a potential decomposition and $`E` is its
mechanical energy. Since $`\partial_tU_k=0` and $`\nabla^0g=0`,
Theorem [6.11](/chapter-6/#paper-6-11) gives conservation.
:::

:::aocm_block "Remark" "" "" ""
This is an ideal massless linear spring between ordered particles:
extension pulls them together and compression pushes them apart.
The domain ends at coincidence. The spring law and its parameters
are supplied for the identification problem; they are not inferred
merely by naming $`m_i\ddot\gamma_i` a force.
See ([Feynman et al. 1963](/references/#cite-feynman1963force), §§12–1 and 21–2) for the prescribed-force
distinction and the ideal linear spring.
:::

::::aocm_block "Proposition" "8.5" "Spring-parameter identification (particle histories)" "paper-8-5"
Fix $`\ell,m_1,m_2,k>0`. Let $`\mathcal M_{F,m_1,m_2,k}` be the
two-particle spring model with rest length $`\ell` and domain
$`D:=\{(t,(q,v_q))\in\mathbb R\times T\mathbb R^2:q_1<q_2\}`.
Let $`I\subseteq\mathbb R` be a nonempty open interval and
$`\gamma\in\operatorname{Adm}_D(I)`.
Set $`e_\gamma:I\to\mathbb R`,
$`e_\gamma(t):=\gamma_2(t)-\gamma_1(t)-\ell`.
Choose $`t_*\in I` with $`e_\gamma(t_*)\ne0`, and put


$$`\rho_1:=\frac{\ddot\gamma_1(t_*)}{e_\gamma(t_*)},
\qquad
\rho_2:=-\frac{\ddot\gamma_2(t_*)}{e_\gamma(t_*)}.`


Then


$$`\begin{gathered}
\gamma\in\operatorname{Mot}_{\mathcal M_{F,m_1,m_2,k}}(I)
\\[2pt]
\Longleftrightarrow\qquad
\left\{
\begin{aligned}
&m_1\rho_1=m_2\rho_2=k,\\
&\forall t\in I,\quad
\ddot\gamma_1(t)=\rho_1e_\gamma(t),\quad
\ddot\gamma_2(t)=-\rho_2e_\gamma(t).
\end{aligned}
\right.
\end{gathered}`



:::aocm_links
[Paper, p. 50](/../output/pdf/aocm.pdf#page=50) · {bpref "lean:AOCM.Particles.Spring.full_history_identification"}[`Particles.Spring.full_history_identification`]
:::
::::

:::aocm_proof
By Proposition [7.2](/chapter-7/#paper-7-2), compatibility with a
parameter triple is equivalent to


$$`m_1\ddot\gamma_1=ke_\gamma,\qquad
m_2\ddot\gamma_2=-ke_\gamma\qquad\text{on }I.`


For a motion, evaluation at $`t_*` gives
$`\rho_i=k/m_i`; substitution proves both conditions on the right.
Conversely, multiplying the two stated acceleration identities by
$`m_1,m_2`, respectively, and using $`m_i\rho_i=k` gives both
particle equations on $`I`.
:::

:::aocm_block "Remark" "" "" ""
The criterion distinguishes fitting at one instant from satisfying the
law throughout $`I`. An independently supplied stiffness or reference
mass fixes the remaining common scale. Agreement on $`I` concerns
only the states visited by the history.
:::

::::aocm_block "Example" "" "An unextended spring gives no mass information" "paper-8-ex3"
Fix $`\ell>0` and $`b,u\in\mathbb R`. The history


$$`\gamma:\mathbb R\to\mathbb R^2,\qquad
\gamma(t):=(b+ut,b+ut+\ell)`


is a motion of $`\mathcal M_{F,m_1,m_2,k}` for every $`m_1,m_2,k>0`.
Its extension and both accelerations vanish identically, so both
particle equations hold. Even fixing $`k` leaves every positive
mass pair compatible with this history.

:::aocm_links
[Paper, p. 51](/../output/pdf/aocm.pdf#page=51) · {bpref "lean:AOCM.Particles.Spring.unextended_history"}[`Particles.Spring.unextended_history`]
:::
::::

::::aocm_block "Proposition" "8.6" "Mass identification (separation history)" "paper-8-6"
Fix $`\ell,k,\beta,m_1,m_2>0`. Let $`\mathcal M_{F,m_1,m_2,k}` be the
two-particle spring model with rest length $`\ell`.
Let $`I\subseteq\mathbb R` be a nonempty open interval.
Let $`r\in C^2(I,(0,\infty))` satisfy


$$`\ddot r=-\beta(r-\ell),\qquad r\not\equiv\ell.`


Then


$$`\begin{gathered}
\exists\gamma\in\operatorname{Mot}_{\mathcal M_{F,m_1,m_2,k}}(I),
\quad\gamma_2-\gamma_1=r
\\[2pt]
\Longleftrightarrow\qquad
\frac1{m_1}+\frac1{m_2}=\frac{\beta}{k}.
\end{gathered}`



:::aocm_links
[Paper, p. 51](/../output/pdf/aocm.pdf#page=51) · {bpref "lean:AOCM.Particles.Spring.separation_identification"}[`Particles.Spring.separation_identification`]
:::
::::

:::aocm_proof
Subtracting the particle equations gives
$`\ddot r=-k(1/m_1+1/m_2)(r-\ell)`.
Since $`r-\ell` is nonzero somewhere, comparison proves necessity.
Conversely, under the stated mass relation, put


$$`\gamma_1(t):=-\frac{m_2}{m_1+m_2}r(t),\qquad
\gamma_2(t):=\frac{m_1}{m_1+m_2}r(t).`


This history is admissible because $`r>0`, has separation $`r`,
and satisfies
$`m_1\ddot\gamma_1=k(r-\ell)`,
$`m_2\ddot\gamma_2=-k(r-\ell)`.
Proposition [7.2](/chapter-7/#paper-7-2) proves sufficiency.
:::

:::aocm_block "Remark" "" "" ""
Here the supplied observation is only separation; the individual
histories may differ between compatible models. The data fix
the combination $`m_1m_2/(m_1+m_2)=k/\beta`, not either mass
separately. This is the classical reduced-mass dependence of the
two-body problem; see ([Tong ](/references/#cite-tongdynamics), Section 2.5.4, equation (2.107)).
:::

# Identification of central pair forces
%%%
number := false
htmlSplit := .never
%%%

:::aocm_block "Remark" "" "" ""
Fix the particle masses, clock, Cartesian description, and external
forces. The particle equations then recover net forces from the
accelerations. Recovering individual pair contributions is a further
question: Simon distinguishes resultant forces from their components
and discusses additional restrictions needed for identification
([Simon 1947](/references/#cite-simon1947), Section V, Definitions 10–15).
The following construction fixes the allowed pairs and imposes both
centrality and action–reaction. It does not derive either condition
from the net dynamics.
:::

::::aocm_block "Definition" "8.7" "Equilibrium operator (central pair forces)" "paper-8-7"
Let $`N,d` be integers with $`N\ge2`, $`d\ge1`, and let
$`\mathscr G\subseteq\{\{i,j\}:1\le i<j\le N\}` be nonempty.
Let $`q\in(\mathbb R^d)^N` satisfy $`q_i\ne q_j` for each
$`\{i,j\}\in\mathscr G`.
Equip $`\mathbb R^{\mathscr G}`, the space of real families indexed by
$`\mathscr G`, and $`(\mathbb R^d)^N` with their Euclidean inner products.
The _equilibrium operator at $`q` for $`\mathscr G`_ is the linear map


$$`\begin{aligned}
\mathsf A_{\mathscr G,q}:\mathbb R^{\mathscr G}&\longrightarrow(\mathbb R^d)^N,\\
\bigl(\mathsf A_{\mathscr G,q}\lambda\bigr)_i
&:=\sum_{j:\{i,j\}\in\mathscr G}
\lambda_{\{i,j\}}(q_j-q_i),\qquad 1\le i\le N.
\end{aligned}`



:::aocm_links
[Paper, p. 52](/../output/pdf/aocm.pdf#page=52) · {bpref "lean:AOCM.Particles.equilibriumLinear"}[`Particles.equilibriumLinear`] · {bpref "lean:AOCM.Particles.equilibriumOperator"}[`Particles.equilibriumOperator`]
:::
::::

:::aocm_block "Remark" "" "" ""
One coefficient assigns opposite forces along a pair's separation;
$`\mathsf A_{\mathscr G,q}` sums their contributions at each particle.
Structural mechanics calls a nonzero element of its kernel a
self-stress ([Pellegrino and Calladine 1986](/references/#cite-pellegrino1986), Section 2): the pair forces are
nonzero but their resultant at every particle vanishes.
Our sign convention gives internal resultants; the cited source uses
balancing applied loads. No elastic law or rigid-bar constraint is
part of this operator.
:::

::::aocm_block "Proposition" "8.8" "Pair-force solvability (pointwise)" "paper-8-8"
Let $`N,d\in\mathbb N`, $`N\geq2`, $`d\geq1`, and
$`\varnothing\ne\mathscr G\subseteq\{\{i,j\}:1\leq i<j\leq N\}`.
Let $`q\in(\mathbb R^d)^N` satisfy $`q_i\ne q_j` on every pair in $`\mathscr G`,
and put $`\mathsf A:=\mathsf A_{\mathscr G,q}:\mathbb R^{\mathscr G}\to(\mathbb R^d)^N`.
For every $`h\in(\mathbb R^d)^N`,


$$`\{\lambda\in\mathbb R^{\mathscr G}:\mathsf A\lambda=h\}\ne\varnothing
\quad\Longleftrightarrow\quad
h\in\operatorname{im}\mathsf A
\quad\Longleftrightarrow\quad
h\perp\ker\mathsf A^{\mathsf T}.`



:::aocm_links
[Paper, p. 52](/../output/pdf/aocm.pdf#page=52) · {bpref "lean:AOCM.Particles.pointwise_pair_existence"}[`Particles.pointwise_pair_existence`] · {bpref "lean:AOCM.Particles.pointwise_pair_range"}[`Particles.pointwise_pair_range`]
:::
::::

:::aocm_proof
The first equivalence is the definition of image. The second is
$`\operatorname{im}\mathsf A=(\ker\mathsf A^{\mathsf T})^\perp`
for finite-dimensional Euclidean spaces.
:::

::::aocm_block "Proposition" "8.9" "Pair-force solution family (pointwise)" "paper-8-9"
Let $`N,d\in\mathbb N`, $`N\geq2`, $`d\geq1`, and
$`\varnothing\ne\mathscr G\subseteq\{\{i,j\}:1\leq i<j\leq N\}`.
Let $`q\in(\mathbb R^d)^N` satisfy $`q_i\ne q_j` on every pair in $`\mathscr G`,
and put $`\mathsf A:=\mathsf A_{\mathscr G,q}:\mathbb R^{\mathscr G}\to(\mathbb R^d)^N`.
Let $`h\in(\mathbb R^d)^N` and $`\lambda_0\in\mathbb R^{\mathscr G}` satisfy
$`\mathsf A\lambda_0=h`. Then


$$`\{\lambda\in\mathbb R^{\mathscr G}:\mathsf A\lambda=h\}
=\lambda_0+\ker\mathsf A.`



:::aocm_links
[Paper, p. 52](/../output/pdf/aocm.pdf#page=52) · {bpref "lean:AOCM.Particles.pointwise_pair_fiber"}[`Particles.pointwise_pair_fiber`]
:::
::::

:::aocm_proof
Linearity gives
$`\mathsf A\lambda=h\iff\mathsf A(\lambda-\lambda_0)=0`.
:::

::::aocm_block "Proposition" "8.10" "Pair-force uniqueness (pointwise)" "paper-8-10"
Let $`N,d\in\mathbb N`, $`N\geq2`, $`d\geq1`, and
$`\varnothing\ne\mathscr G\subseteq\{\{i,j\}:1\leq i<j\leq N\}`.
Let $`q\in(\mathbb R^d)^N` satisfy $`q_i\ne q_j` on every pair in $`\mathscr G`,
and put $`\mathsf A:=\mathsf A_{\mathscr G,q}:\mathbb R^{\mathscr G}\to(\mathbb R^d)^N`.
For every $`h\in\operatorname{im}\mathsf A`,


$$`\bigl(\exists!\lambda\in\mathbb R^{\mathscr G},\ \mathsf A\lambda=h\bigr)
\quad\Longleftrightarrow\quad
\ker\mathsf A=\{0\}.`



:::aocm_links
[Paper, p. 52](/../output/pdf/aocm.pdf#page=52) · {bpref "lean:AOCM.Particles.pointwise_pair_unique"}[`Particles.pointwise_pair_unique`]
:::
::::

:::aocm_proof
Choose $`\lambda_0` with $`\mathsf A\lambda_0=h`.
By Proposition [8.9](/chapter-8/#paper-8-9), the solution set is
$`\lambda_0+\ker\mathsf A`, which is a singleton exactly when the kernel is zero.
:::

::::aocm_block "Example" "" "Balanced resultants without a central pair realization" "paper-8-ex4"
Take $`N=3`, $`d=2`, and
$`\mathscr G=\{\{1,2\},\{1,3\},\{2,3\}\}`. Set


$$`\begin{aligned}
q_1&=(0,0),& q_2&=(1,0),& q_3&=(2,0),\\
h_1&=(0,1),& h_2&=(0,-2),& h_3&=(0,1).
\end{aligned}`


Then $`\sum_i h_i=0` and $`\sum_i q_i\wedge h_i=0`.
Nevertheless $`h\notin\operatorname{im}\mathsf A_{\mathscr G,q}`:
every pair separation is horizontal, so every component of
$`\mathsf A_{\mathscr G,q}\lambda` is horizontal.
Thus zero total force and torque do not suffice for such a realization.

:::aocm_links
[Paper, p. 53](/../output/pdf/aocm.pdf#page=53) · {bpref "lean:AOCM.Particles.Examples.balanced_not_realizable"}[`Particles.Examples.balanced_not_realizable`]
:::
::::

::::aocm_block "Definition" "8.11" "Central pair-force realization" "paper-8-11"
Let $`\mathcal M_F` be a [Newtonian particle model](/chapter-7/#paper-7-1)
with $`N\ge2` particles in $`\mathbb R^d`, evolution domain $`D`,
masses $`m_i>0`, and resultant force laws $`f_i\in C^1(D,\mathbb R^d)`.
Fix external force laws $`f_i^{\mathrm{ext}}\in C^1(D,\mathbb R^d)`
for $`1\le i\le N`.
Fix $`\varnothing\ne\mathscr G\subseteq\{\{i,j\}:1\leq i<j\leq N\}`,
and suppose that
$`q_i\ne q_j` for every $`z=(t,(q,v_q))\in D` and
$`\{i,j\}\in\mathscr G`.
A map $`\lambda\in C^1(D,\mathbb R^{\mathscr G})` is called a
_central pair-force realization of $`\mathcal M_F` relative to
$`(f_i^{\mathrm{ext}})` and $`\mathscr G`_ if and only if


$$`\forall z=(t,(q,v_q))\in D,\qquad
\mathsf A_{\mathscr G,q}\lambda(z)
=\bigl(f_i(z)-f_i^{\mathrm{ext}}(z)\bigr)_{i=1}^N.`



:::aocm_links
[Paper, p. 53](/../output/pdf/aocm.pdf#page=53) · {bpref "lean:AOCM.Particles.PairProblem"}[`Particles.PairProblem`] · {bpref "lean:AOCM.Particles.PairProblem.IsRealization"}[`Particles.PairProblem.IsRealization`]
:::
::::

::::aocm_block "Proposition" "8.12" "Central pair-force correspondence" "paper-8-12"
Let $`\mathcal M_F` be a Newtonian particle model with $`N\geq2`
particles in $`\mathbb R^d`, domain $`D`, and resultant laws
$`f_i\in C^1(D,\mathbb R^d)`. Fix external laws
$`f_i^{\mathrm{ext}}\in C^1(D,\mathbb R^d)` and
$`\varnothing\ne\mathscr G\subseteq\{\{i,j\}:1\leq i<j\leq N\}`.
Assume $`q_i\ne q_j` for all $`(t,(q,v_q))\in D` and
$`\{i,j\}\in\mathscr G`.
The assignment


$$`\lambda\longmapsto(f_{ij})_{i\ne j},\qquad
f_{ij}(z):=
\begin{cases}
\lambda_{\{i,j\}}(z)(q_j-q_i),&\{i,j\}\in\mathscr G,\\
0,&\{i,j\}\notin\mathscr G,
\end{cases}
\qquad z=(t,(q,v_q))\in D,\quad i\ne j`


is a bijection between central pair-force realizations and $`C^1`
interaction decompositions with the prescribed external forces that
satisfy action–reaction, centrality, and $`f_{ij}=0` on disallowed pairs.
Its inverse assigns, for each allowed pair $`\{i,j\}` with $`i<j`,


$$`\lambda_{\{i,j\}}(z):=
\frac{\langle f_{ij}(z),q_j-q_i\rangle}{\|q_j-q_i\|^2},
\qquad z=(t,(q,v_q))\in D.`



:::aocm_links
[Paper, p. 53](/../output/pdf/aocm.pdf#page=53) · {bpref "lean:AOCM.Particles.PairProblem.coefficient_correspondence"}[`Particles.PairProblem.coefficient_correspondence`]
:::
::::

:::aocm_proof
The displayed pair laws are $`C^1`, reciprocal, and central.
Their sum on each particle is the corresponding component of
$`\mathsf A_{\mathscr G,q}\lambda(z)`, hence equals
$`f_i(z)-f_i^{\mathrm{ext}}(z)`.
Conversely, the displayed inverse coefficient is $`C^1` because its
denominator never vanishes. Centrality and reciprocity recover
both ordered pair laws from this unique coefficient.
The decomposition identity gives
$`\mathsf A_{\mathscr G,q}\lambda(z)
=(f_i(z)-f_i^{\mathrm{ext}}(z))_{i=1}^N`.
:::

:::aocm_block "Remark" "" "" ""
The pair labels specify which particles receive the forces;
$`\lambda(z)` may still depend on the entire state. Pair-only
dependence and a physical superposition principle are additional
restrictions, not consequences of the sum.
:::

::::aocm_block "Proposition" "8.13" "Pair-force identification (regular laws)" "paper-8-13"
Let $`\mathcal M_F` be a Newtonian particle model with $`N\geq2`
particles in $`\mathbb R^d`, domain $`D`, and resultant laws
$`f_i\in C^1(D,\mathbb R^d)`. Fix external laws
$`f_i^{\mathrm{ext}}\in C^1(D,\mathbb R^d)` and
$`\varnothing\ne\mathscr G\subseteq\{\{i,j\}:1\leq i<j\leq N\}`.
Assume $`q_i\ne q_j` for all $`(t,(q,v_q))\in D` and
$`\{i,j\}\in\mathscr G`.
Define $`h\in C^1(D,(\mathbb R^d)^N)` by
$`h(z):=(f_i(z)-f_i^{\mathrm{ext}}(z))_{i=1}^N`, and put
$`\mathsf A_z:=\mathsf A_{\mathscr G,\pi_D(z)}` for $`z\in D`.
Assume $`\ker\mathsf A_z=\{0\}` for every $`z\in D`.
Then


$$`\begin{aligned}
&\bigl(\exists!\lambda\in C^1(D,\mathbb R^{\mathscr G}),\quad\forall z\in D,\quad
\mathsf A_z\lambda(z)=h(z)\bigr)\\
&\quad\Longleftrightarrow\quad
\forall z\in D,\quad h(z)\in\operatorname{im}\mathsf A_z.
\end{aligned}`



:::aocm_links
[Paper, p. 54](/../output/pdf/aocm.pdf#page=54) · {bpref "lean:AOCM.Particles.PairProblem.regular_pair_identification"}[`Particles.PairProblem.regular_pair_identification`] · {bpref "lean:AOCM.Particles.PairProblem.regular_pair_formula"}[`Particles.PairProblem.regular_pair_formula`]
:::
::::

:::aocm_proof
Necessity follows from Proposition [8.8](/chapter-8/#paper-8-8).
Conversely, assume the image condition and define


$$`\lambda:D\to\mathbb R^{\mathscr G},\qquad
\lambda(z):=(\mathsf A_z^{\mathsf T}\mathsf A_z)^{-1}
\mathsf A_z^{\mathsf T}h(z).`


Injectivity of $`\mathsf A_z` makes
$`\mathsf A_z^{\mathsf T}\mathsf A_z` positive definite. The image
condition gives $`\mathsf A_z\lambda(z)=h(z)`.
The entries of $`\mathsf A_z` depend smoothly on $`\pi_D(z)`,
matrix inversion is smooth on invertible matrices, and $`h` is $`C^1`.
Thus $`\lambda\in C^1(D,\mathbb R^{\mathscr G})`; pointwise uniqueness follows
from Proposition [8.10](/chapter-8/#paper-8-10).
:::

:::aocm_block "Remark" "" "" ""
The regular-law result concerns a supplied net law on all of $`D`.
A single observed history supplies force data only along its
time–state history. With fixed mass and reference data, recovery
from all local motions is addressed by
Proposition [2.20](/chapter-2/#paper-2-20).
:::

::::aocm_block "Example" "" "Identical dynamics with different pair forces" "paper-8-ex5"
Take $`N=3`, $`d=1`, fixed $`m_i>0`, and


$$`Q=\mathbb R^3,\qquad
D:=\{(t,(q,v_q))\in\mathbb R\times TQ:q_1<q_2<q_3\},
\qquad f_i=f_i^{\mathrm{ext}}=0.`


For $`\mathscr G=\{\{1,2\},\{1,3\},\{2,3\}\}`, both the zero map
and the smooth law $`\sigma:D\to\mathbb R^{\mathscr G}` defined by


$$`\sigma\bigl((t,(q,v_q))\bigr):=
\left(\frac1{q_2-q_1},-\frac1{q_3-q_1},\frac1{q_3-q_2}\right)`


are central pair-force realizations, with coordinates ordered as
$`\{1,2\},\{1,3\},\{2,3\}`. For every $`z=(t,(q,v_q))\in D`,


$$`\mathsf A_{\mathscr G,q}\sigma(z)
=(1-1,-1+1,1-1)=0.`


The second realization has $`f_{12}=1`, $`f_{13}=-1`, and
$`f_{23}=1`, whereas the first has zero pair forces.
Both give exactly the same net equations $`\ddot\gamma_i=0`
and the same motions in $`D`.

:::aocm_links
[Paper, p. 54](/../output/pdf/aocm.pdf#page=54) · {bpref "lean:AOCM.Particles.Examples.invisible_pair_forces"}[`Particles.Examples.invisible_pair_forces`]
:::
::::

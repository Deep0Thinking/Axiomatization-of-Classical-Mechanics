import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "1. States, Configurations, and Histories" =>
%%%
tag := "chapter-1"
file := "chapter-1"
htmlSplit := .never
number := false
%%%

# State manifolds and evolution domains
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "1.1" "State manifold" "paper-1-1"
A smooth manifold $`S` is called a _state manifold_ if and only if
it is finite-dimensional, Hausdorff, second countable, and without boundary.

:::aocm_links
[Paper, p. 9](/../output/pdf/aocm.pdf#page=9) · {bpref "lean:AOCM.StateManifold"}[`StateManifold`]
:::
::::

::::aocm_block "Definition" "1.2" "Evolution domain" "paper-1-2"
Let $`S` be a state manifold. A subset $`D\subseteq\mathbb R\times S`
is called an _evolution domain over $`S`_ if and only if
$`D` is nonempty and open in $`\mathbb R\times S`.

:::aocm_links
[Paper, p. 9](/../output/pdf/aocm.pdf#page=9) · {bpref "lean:AOCM.StateDomain"}[`StateDomain`]
:::
::::

:::aocm_block "Remark" "" "" ""
The domain records where the chosen law applies. Excluding collision
states, for example, does not specify what happens at a collision.
:::

:::aocm_block "Remark" "" "" ""
The topological hypotheses delimit the local evolution theory.
Openness lets $`D` inherit the ambient smooth structure and gives
each admitted state a neighborhood in which to evolve. On a nonopen
set, existence of an ambient solution does not ensure that it remains
in the set. Connectedness is unnecessary: each motion remains in one
connected component of $`D`.
:::

::::aocm_block "Definition" "1.3" "Time projection" "paper-1-3"
Let $`S` be a state manifold and $`D\subseteq\mathbb R\times S`
an evolution domain. Its _time projection_ is the smooth map


$$`\tau_D:D\to\mathbb R,\qquad \tau_D\bigl((t,s)\bigr):=t.`



:::aocm_links
[Paper, p. 9](/../output/pdf/aocm.pdf#page=9) · {bpref "lean:AOCM.StateDomain.time"}[`StateDomain.time`] · {bpref "lean:AOCM.StateDomain.time_smooth"}[`StateDomain.time_smooth`]
:::
::::

:::aocm_block "Remark" "" "" ""
The state manifold specifies the variables retained by a model.
It need not be a tangent bundle and supplies no distinguished
configuration projection or position–velocity interpretation. Tangent states and cotangent states
will give different mechanical instances of this common construction.
:::

# Configurations and tangent states
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "1.4" "Configuration manifold" "paper-1-4"
A smooth manifold $`Q` is called a _configuration manifold_
if and only if it is nonempty, finite-dimensional, Hausdorff,
second countable, and without boundary ([Lee 2013](/references/#cite-lee2013smooth)).

:::aocm_links
[Paper, p. 9](/../output/pdf/aocm.pdf#page=9) · {bpref "lean:AOCM.ConfigurationManifold"}[`ConfigurationManifold`]
:::
::::

:::aocm_block "Remark" "" "" ""
Configuration manifolds and their tangent bundles are standard in
geometric mechanics ([Arnold 1989](/references/#cite-arnold1989mathematical), Chapter 4).
Finite dimension restricts the present theory to finitely many
configuration variables. A time-independent position constraint can
be incorporated into $`Q` when its allowed configurations form a
smooth manifold: a fixed-length planar pendulum uses a circle.
This choice describes the allowed arrangements
([Sussman and Wisdom 2015](/references/#cite-sussmanwisdom2015), Sections 1.1–1.2); it does not specify
reaction forces or a rule for impacts. A boundary representing
possible rigid contact requires a separate treatment.
:::

::::aocm_block "Definition" "1.5" "Configuration" "paper-1-5"
For a configuration manifold $`Q`, an element $`q\in Q` is called
a _configuration_.

:::aocm_links
[Paper, p. 9](/../output/pdf/aocm.pdf#page=9) · {bpref "lean:AOCM.ConfigurationManifold.Configuration"}[`ConfigurationManifold.Configuration`]
:::
::::

:::aocm_block "Notation" "" "Tangent and cotangent elements" "sec-tangent-types"
For a finite-dimensional smooth manifold $`M`, write


$$`\begin{aligned}
TM&=\{(x,w_x):x\in M,\ w_x\in T_xM\},\\
T^*M&=\{(x,\alpha_x):x\in M,\ \alpha_x\in(T_xM)^*\}.
\end{aligned}`


Thus $`w_x\in T_xM` and $`(x,w_x)\in TM` have different types;
write $`T_x^*M:=(T_xM)^*`
([Lee 2013](/references/#cite-lee2013smooth), Chapters 3 and 10–11).
:::

::::aocm_block "Definition" "1.6" "Velocity" "paper-1-6"
For a configuration manifold $`Q` and $`q\in Q`, an element
$`v_q\in T_qQ` is called a
_velocity at $`q`_.

:::aocm_links
[Paper, p. 10](/../output/pdf/aocm.pdf#page=10) · {bpref "lean:AOCM.ConfigurationManifold.Velocity"}[`ConfigurationManifold.Velocity`]
:::
::::

::::aocm_block "Definition" "1.7" "Kinematic state" "paper-1-7"
For a configuration manifold $`Q`, an element $`(q,v_q)\in TQ` is
called a _kinematic state_.

:::aocm_links
[Paper, p. 10](/../output/pdf/aocm.pdf#page=10) · {bpref "lean:AOCM.ConfigurationManifold.KinematicState"}[`ConfigurationManifold.KinematicState`]
:::
::::

:::aocm_block "Remark" "" "" ""
The configuration records the system's arrangement; a chart assigns
numbers to that arrangement ([Sussman and Wisdom 2015](/references/#cite-sussmanwisdom2015), Sections 1.1–1.2).
The tangent vector records its instantaneous change. Opposite velocities
at the same pendulum position give different states.
Membership in $`TQ` specifies kinematic possibilities;
it does not assert that these variables suffice to determine evolution.
:::

:::aocm_block "Remark" "" "" ""
The tangent bundle
captures the velocity conditions imposed by membership in $`Q`.
A further restriction to a proper linear subspace of each $`T_qQ`,
as in rolling constraints, cannot be encoded by an open velocity
domain. Such restrictions require additional data
([Lewis 2017](/references/#cite-lewis2017foundations), Section 5.5).
:::

:::aocm_block "Notation" "" "Tangent maps and coordinate differentials" "prereq-tangent-map"
For finite-dimensional smooth manifolds $`M,N` and
$`f\in C^1(M,N)`, write, for $`x\in M`,


$$`\begin{aligned}
T_xf&:T_xM\to T_{f(x)}N,\\
Tf&:TM\to TN,\qquad Tf((x,w_x)):=(f(x),T_xf[w_x]).
\end{aligned}`


For $`x\in O`, an open inclusion $`j:O\hookrightarrow M` identifies $`T_xO`
with $`T_xM` through $`T_xj`. Let $`V,V'` be finite-dimensional
real vector spaces and $`O\subseteq V`, $`O'\subseteq V'` open.
For $`y\in O`, the canonical map
$`\iota_y:V\to T_yO` sends $`v` to the tangent of
$`s\mapsto y+sv`, defined near $`0`, at $`s=0`. Its dual identifies $`T_y^*O`
with $`V^*`. For $`f\in C^1(M,O)` and
$`g\in C^1(O,O')`, put


$$`df_x:=\iota_{f(x)}^{-1}\circ T_xf:T_xM\to V,\qquad
Dg_y:=dg_y\circ\iota_y:V\to V'.`


Here $`D^2g_y:V\times V\to V'`, when it exists, is the ordinary
second derivative ([Lee 2013](/references/#cite-lee2013smooth), Chapter 3).
:::

::::aocm_block "Example" "" "Velocities on a circle" "paper-1-ex1"
Let $`Q=S^1:=\{q\in\mathbb R^2:q\cdot q=1\}`, with inclusion
$`j:S^1\hookrightarrow\mathbb R^2`. Identify $`T_qS^1` with its image under
$`dj_q:T_qS^1\to\mathbb R^2`. The _velocities on the circle_ at $`q` are


$$`T_qS^1=\{v_q\in\mathbb R^2:q\cdot v_q=0\}.`


The derivative of $`q\mapsto q\cdot q` is
$`v_q\mapsto2q\cdot v_q`; its kernel is the tangent space of this
regular level set ([Lee 2013](/references/#cite-lee2013smooth), Chapter 5).

:::aocm_links
[Paper, p. 10](/../output/pdf/aocm.pdf#page=10) · {bpref "lean:AOCM.Pendulum.tangent_representation"}[`Pendulum.tangent_representation`] · {bpref "lean:AOCM.Pendulum.tangent_representation_injective"}[`Pendulum.tangent_representation_injective`] · {bpref "lean:AOCM.Pendulum.inclusion_embedding"}[`Pendulum.inclusion_embedding`] · {bpref "lean:AOCM.SphereGeometry.unit_sphere_inclusion_embedding"}[`SphereGeometry.unit_sphere_inclusion_embedding`]
:::
::::

::::aocm_block "Example" "" "States on a circle" "paper-1-ex2"
Let $`S^1:=\{q\in\mathbb R^2:q\cdot q=1\}`. Under the tangent-space
identification induced by $`S^1\hookrightarrow\mathbb R^2`, the
_states on the circle_ form


$$`TS^1=\{(q,v_q)\in\mathbb R^2\times\mathbb R^2:q\cdot q=1,\ q\cdot v_q=0\}.`


For $`q=(0,1)`, these states are $`((0,1),(u,0))`, $`u\in\mathbb R`,
by the tangent-space calculation in the
[velocity example](/chapter-1/#paper-1-ex1).

:::aocm_links
[Paper, p. 11](/../output/pdf/aocm.pdf#page=11) · {bpref "lean:AOCM.Pendulum.state_representation"}[`Pendulum.state_representation`]
:::
::::

# Kinematic evolution states
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "1.8" "Kinematic evolution space" "paper-1-8"
For a configuration manifold $`Q`, its _kinematic evolution space_ is
$`\mathcal E_Q:=\mathbb R\times TQ`.

:::aocm_links
[Paper, p. 11](/../output/pdf/aocm.pdf#page=11) · {bpref "lean:AOCM.ConfigurationManifold.EvolutionSpace"}[`ConfigurationManifold.EvolutionSpace`]
:::
::::

::::aocm_block "Definition" "1.9" "Kinematic evolution state" "paper-1-9"
For a configuration manifold $`Q`, an element
$`z=(t,(q,v_q))\in\mathcal E_Q` is called an
_kinematic evolution state_.

:::aocm_links
[Paper, p. 11](/../output/pdf/aocm.pdf#page=11) · {bpref "lean:AOCM.ConfigurationManifold.state"}[`ConfigurationManifold.state`]
:::
::::

::::aocm_block "Definition" "1.10" "Configuration projection" "paper-1-10"
Let $`Q` be a configuration manifold and $`D\subseteq\mathcal E_Q`
an evolution domain. The _configuration projection_ is the smooth map


$$`\pi_D:D\to Q,\qquad \pi_D\bigl((t,(q,v_q))\bigr):=q.`



:::aocm_links
[Paper, p. 11](/../output/pdf/aocm.pdf#page=11) · {bpref "lean:AOCM.EvolutionDomain.configuration"}[`EvolutionDomain.configuration`]
:::
::::

# Configuration histories and state lifts
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "1.11" "Configuration history" "paper-1-11"
Let $`Q` be a configuration manifold and $`I\subseteq\mathbb R`
a nonempty open interval. A _configuration history on $`I`_
is a curve $`\gamma\in C^2(I,Q)`.

:::aocm_links
[Paper, p. 11](/../output/pdf/aocm.pdf#page=11) · {bpref "lean:AOCM.ConfigurationHistory"}[`ConfigurationHistory`]
:::
::::

:::aocm_block "Notation" "" "Curve derivatives" "not-curve-derivatives"
Unless stated otherwise, $`I,J\subseteq\mathbb R` denote nonempty open
intervals. Write $`\mathbf1_t:=\iota_t(1)\in T_t\mathbb R`, also regarded
as an element of $`T_tI` when $`t\in I`. For a smooth manifold
$`M` and $`\beta\in C^1(I,M)`, write
$`\dot\beta(t):=T_t\beta[\mathbf1_t]`.
For vector-valued curves this agrees with the ordinary derivative
under the canonical identification.
:::

::::aocm_block "Definition" "1.12" "Velocity along a history" "paper-1-12"
Let $`Q` be a configuration manifold, $`I\subseteq\mathbb R` a nonempty
open interval, and $`\gamma\in C^2(I,Q)` a configuration history.
Its _velocity along the history_ is the family


$$`\dot\gamma(t):=T_t\gamma[\mathbf 1_t]\in T_{\gamma(t)}Q,
\qquad t\in I,`


where $`\mathbf 1_t\in T_tI` is the unit time vector.

:::aocm_links
[Paper, p. 11](/../output/pdf/aocm.pdf#page=11) · {bpref "lean:AOCM.ConfigurationHistory.velocity"}[`ConfigurationHistory.velocity`]
:::
::::

::::aocm_block "Definition" "1.13" "Time–state history" "paper-1-13"
Let $`Q` be a configuration manifold, $`I\subseteq\mathbb R` a nonempty
open interval, and $`\gamma\in C^2(I,Q)` a configuration history.
Its _time–state history_ is the curve


$$`\ell_\gamma:I\to\mathcal E_Q,\qquad
\ell_\gamma(t):=\bigl(t,(\gamma(t),\dot\gamma(t))\bigr).`



:::aocm_links
[Paper, p. 11](/../output/pdf/aocm.pdf#page=11) · {bpref "lean:AOCM.ConfigurationHistory.timeStateHistory"}[`ConfigurationHistory.timeStateHistory`]
:::
::::

::::aocm_block "Definition" "1.14" "Admissible history" "paper-1-14"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`I\subseteq\mathbb R` a nonempty open interval.
The _admissible histories in $`D` on $`I`_ form


$$`\operatorname{Adm}_D(I)
:=\{\gamma\in C^2(I,Q):\ell_\gamma(I)\subseteq D\}.`


For $`\gamma\in\operatorname{Adm}_D(I)`, the same symbol
$`\ell_\gamma` denotes its corestriction $`I\to D`.

:::aocm_links
[Paper, p. 11](/../output/pdf/aocm.pdf#page=11) · {bpref "lean:AOCM.AdmissibleHistory"}[`AdmissibleHistory`]
:::
::::

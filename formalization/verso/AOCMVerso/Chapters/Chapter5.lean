import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "5. Reference Structure and Identifiability" =>
%%%
tag := "chapter-5"
file := "chapter-5"
htmlSplit := .never
number := false
%%%

# Identifying the evolution law
%%%
number := false
htmlSplit := .never
%%%

:::aocm_block "Remark" "" "" ""
With the state space, domain, and clock fixed,
Proposition [2.20](/chapter-2/#paper-2-20) determines the field from all
local motions. This is identification of a law from a motion family;
uniqueness of motion from one initial state is a different assertion.
:::

::::aocm_block "Example" "" "One history does not determine the law" "paper-5-ex1"
Let $`I\subseteq\mathbb R` be a nonempty open interval. On $`Q=\mathbb R`,
$`D=\mathcal E_Q`, the distinct smooth laws
$`\ddot\gamma=0` and $`\ddot\gamma=\gamma` both admit
$`\gamma(t)\equiv0`, using Cartesian representatives.
Thus _one history does not determine the law_: the acceleration
at other states remains undetermined.

:::aocm_links
[Paper, p. 29](/../output/pdf/aocm.pdf#page=29) · {bpref "lean:AOCM.ReferenceExamples.one_history"}[`ReferenceExamples.one_history`]
:::
::::

::::aocm_block "Definition" "5.1" "Dynamical equivalence (fixed state space and clock)" "paper-5-1"
Let $`S` be a state manifold and $`D\subseteq\mathbb R\times S` an evolution
domain. For $`j=1,2` and each nonempty open interval $`I\subseteq\mathbb R`,
let $`M_{j,I}` be a set and $`\ell_{j,I}:M_{j,I}\to C^1(I,D)`
an injective map satisfying


$$`\forall h\in M_{j,I}\ \forall t\in I,\qquad
\tau_D(\ell_{j,I}(h)(t))=t.`


The families $`M_1=(M_{1,I})_I` and $`M_2=(M_{2,I})_I` are
_dynamically equivalent through their prescribed lifts_ if and only if


$$`\forall I\subseteq\mathbb R\text{ nonempty open interval},\qquad
\ell_{1,I}(M_{1,I})=\ell_{2,I}(M_{2,I}).`



:::aocm_links
[Paper, p. 29](/../output/pdf/aocm.pdf#page=29) · {bpref "lean:AOCM.MotionSpecification.DynamicallyEquivalent"}[`MotionSpecification.DynamicallyEquivalent`]
:::
::::

::::aocm_block "Proposition" "5.2" "Dynamical equivalence: common evolution" "paper-5-2"
Let $`\mathscr E_j=(S,D,\Gamma_j)`, $`j\in\{1,2\}`, be evolution models.
For each nonempty open interval $`I\subseteq\mathbb R`, let $`M_{j,I}`
be a set and $`\ell_{j,I}:M_{j,I}\to C^1(I,D)` an injective map with
$`\tau_D(\ell_{j,I}(h)(t))=t` for $`h\in M_{j,I}`, $`t\in I`.
Put $`M_j:=(M_{j,I})_I`, $`\ell_j:=(\ell_{j,I})_I`, and assume
$`\mathscr E_j\mathrel{⤇}_{\ell_j}M_j`. Then


$$`\Gamma_1=\Gamma_2
\quad\Longleftrightarrow\quad
\forall I\subseteq\mathbb R\text{ nonempty open interval},\quad
\ell_{1,I}(M_{1,I})=\ell_{2,I}(M_{2,I}).`



:::aocm_links
[Paper, p. 30](/../output/pdf/aocm.pdf#page=30) · {bpref "lean:AOCM.MotionSpecification.Realizes.dynamicallyEquivalent_iff_field_eq"}[`MotionSpecification.Realizes.dynamicallyEquivalent_iff_field_eq`]
:::
::::

:::aocm_proof
Realization gives
$`\ell_{j,I}(M_{j,I})=\operatorname{Mot}_{\mathscr E_j}(I)`.
Apply Proposition [2.20](/chapter-2/#paper-2-20).
:::

::::aocm_block "Proposition" "5.3" "Dynamical equivalence: native-motion correspondence" "paper-5-3"
Let $`\mathscr E_j=(S,D,\Gamma_j)`, $`j\in\{1,2\}`, be evolution models
with $`\Gamma_1=\Gamma_2`. For each nonempty open interval $`I\subseteq\mathbb R`,
let $`M_{j,I}` be a set and $`\ell_{j,I}:M_{j,I}\to C^1(I,D)`
an injective map with $`\tau_D(\ell_{j,I}(h)(t))=t` for
$`h\in M_{j,I}`, $`t\in I`.
Assume $`\mathscr E_j\mathrel{⤇}_{\ell_j}M_j`, where
$`M_j:=(M_{j,I})_I`, $`\ell_j:=(\ell_{j,I})_I`.
For every such $`I`, there is a unique bijection


$$`\Phi_I:M_{1,I}\longrightarrow M_{2,I},\qquad
\ell_{2,I}\circ\Phi_I=\ell_{1,I}.`



:::aocm_links
[Paper, p. 30](/../output/pdf/aocm.pdf#page=30) · {bpref "lean:AOCM.MotionSpecification.Realizes.motionEquivTo_lift"}[`MotionSpecification.Realizes.motionEquivTo_lift`] · {bpref "lean:AOCM.MotionSpecification.Realizes.motionEquivTo_unique"}[`MotionSpecification.Realizes.motionEquivTo_unique`]
:::
::::

:::aocm_proof
By Proposition [5.2](/chapter-5/#paper-5-2), the two lifts have the
same image. Composing the first with the inverse of the second onto
this image gives $`\Phi_I`. Injectivity of $`\ell_{2,I}` gives uniqueness.
:::

:::aocm_block "Remark" "" "" ""
This equivalence preserves the specified time–state histories.
It does not identify masses, forces, actions, or distinguished
observables. A claim about an observable must additionally specify
how its values correspond. Comparisons on different state spaces
require an explicit state transformation, as in the Legendre
correspondence below; a bare bijection of solution sets is insufficient.
:::

# Freedom in Newtonian models
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "5.4" "Change of reference connection" "paper-5-4"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model, and let
$`\widetilde\nabla` be
another reference connection on $`Q`. Write
$`S:=\widetilde\nabla-\nabla`.
Define $`\widetilde F\in\operatorname{Force}^1(D)` by


$$`\widetilde F(z):=F(z)+g_q^\flat(S_q(v_q,v_q)),
 \qquad z=(t,(q,v_q))\in D.`


Then


$$`\Gamma_{g,\widetilde\nabla,\widetilde F}
 =\Gamma_{g,\nabla,F}.`



:::aocm_links
[Paper, p. 30](/../output/pdf/aocm.pdf#page=30) · {bpref "lean:AOCM.MassMetric.compensatedForce_apply"}[`MassMetric.compensatedForce_apply`] · {bpref "lean:AOCM.MassMetric.change_reference"}[`MassMetric.change_reference`]
:::
::::

:::aocm_proof
The difference of connections is tensorial. Since both connections
have zero torsion, $`S(X,Y)-S(Y,X)=0` for all vector fields $`X,Y`.
Thus $`S` is symmetric.
For any $`C^2` history $`\gamma`,


$$`A_{\widetilde\nabla,\gamma}(t)
 =A_{\nabla,\gamma}(t)+S_{\gamma(t)}(\dot\gamma(t),\dot\gamma(t)).`


Hence the force equations of Proposition [4.15](/chapter-4/#paper-4-15) for the two models are equivalent. The
new force is $`C^1` by its displayed formula. Equality of the laws follows
from Propositions [2.15](/chapter-2/#paper-2-15)
and [2.20](/chapter-2/#paper-2-20).
:::

:::aocm_block "Remark" "" "" ""
The configurations, clock, and histories remain fixed; the reference
connection and assigned force change together. This is a freedom in
the model of one law, not a change of coordinates or a criterion
for identifying a physical inertial observer. An independently
specified interaction need not permit this compensating force.
:::

::::aocm_block "Proposition" "5.5" "Common mass–force scaling" "paper-5-5"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model.
For every $`\lambda>0`,


$$`\Gamma_{\lambda g,\nabla,\lambda F}=\Gamma_{g,\nabla,F}.`



:::aocm_links
[Paper, p. 31](/../output/pdf/aocm.pdf#page=31) · {bpref "lean:AOCM.MassMetric.common_scaling"}[`MassMetric.common_scaling`]
:::
::::

:::aocm_proof
The equation $`(\lambda g)^\flat A=\lambda F` is equivalent to
$`g^\flat A=F`. Apply Propositions [4.15](/chapter-4/#paper-4-15),
[2.15](/chapter-2/#paper-2-15), and [2.20](/chapter-2/#paper-2-20).
:::

:::aocm_block "Remark" "" "" ""
Fix $`Q`, $`D\subseteq\mathcal E_Q`, and
$`\Gamma\in\operatorname{SODE}^1(D)`.
Theorem [4.13](/chapter-4/#paper-4-13) allows every mass metric and
reference connection when the force may vary accordingly. Motions alone
therefore do not identify the Newtonian data. Prescribed interactions
or independent calibrations restrict this freedom; compare the
identifiability analyses in ([Simon 1954](/references/#cite-simon1954); [McKinsey et al. 1953](/references/#cite-mckinsey1953)).
:::

:::aocm_block "Remark" "" "" ""
Common mass–force scaling changes both supplied quantities; Landau
and Lifshitz discuss its free-particle Lagrangian counterpart
([Landau and Lifshitz 1976](/references/#cite-landau1976mechanics), §4). In mutual gravitation with fixed $`G`,
scaling every mass by $`\lambda` scales pair forces by $`\lambda^2`,
so Proposition [5.5](/chapter-5/#paper-5-5) does not imply unchanged dynamics.
For the resulting mass-identification question, see ([Martens 2018](/references/#cite-martens2018)).
:::

# Free reference motion
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "5.6" "Geodesic motion (affinely parametrized)" "paper-5-6"
Let $`Q` be a configuration manifold, $`\nabla` a reference connection
on $`Q`, and $`I\subseteq\mathbb R` a nonempty open interval.
The set of _affinely parametrized geodesic motions of $`\nabla`_,
also called _free reference histories_, is


$$`\mathscr F_\nabla(I):=
\{\gamma\in C^2(I,Q):\forall t\in I,\ A_{\nabla,\gamma}(t)=0\}.`



:::aocm_links
[Paper, p. 31](/../output/pdf/aocm.pdf#page=31) · {bpref "lean:AOCM.ReferenceConnection.IsFreeHistory"}[`ReferenceConnection.IsFreeHistory`]
:::
::::

::::aocm_block "Proposition" "5.7" "Unforced motions" "paper-5-7"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`. Then


$$`\gamma\in\mathscr F_\nabla(I)
\quad\Longleftrightarrow\quad
\forall t\in I,\ F(\ell_\gamma(t))=0.`



:::aocm_links
[Paper, p. 31](/../output/pdf/aocm.pdf#page=31) · {bpref "lean:AOCM.NewtonianModel.unforced_iff"}[`NewtonianModel.unforced_iff`]
:::
::::

:::aocm_proof
By Definition [4.10](/chapter-4/#paper-4-10), $`\gamma` satisfies the
Newtonian principle of Definition [4.8](/chapter-4/#paper-4-8).
Invertibility of $`g^\flat` makes zero force equivalent to
zero covariant acceleration.
:::

# Inertial Cartesian descriptions
%%%
number := false
htmlSplit := .never
%%%

:::aocm_block "Notation" "" "Cartesian connection" ""
On an open subset of $`\mathbb R^n`, $`\nabla^0` denotes the flat
connection with zero coefficients in Cartesian coordinates.
:::

::::aocm_block "Proposition" "5.8" "Newton's first law (Cartesian form)" "paper-5-8"
Let $`I\subseteq\mathbb R` be a nonempty open interval and
$`\gamma\in C^2(I,\mathbb R^3)`. Then


$$`\gamma\in\mathscr F_{\nabla^0}(I)
\quad\Longleftrightarrow\quad
\exists q_0,u_0\in\mathbb R^3\ \forall t\in I,\quad
\gamma(t)=q_0+tu_0.`



:::aocm_links
[Paper, p. 31](/../output/pdf/aocm.pdf#page=31) · {bpref "lean:AOCM.Cartesian.newton_first_law"}[`Cartesian.newton_first_law`]
:::
::::

:::aocm_proof
The free equation is $`\ddot\gamma=0`; integrating twice on $`I` gives
exactly the displayed histories.
:::

::::aocm_block "Definition" "5.9" "Cartesian change of description" "paper-5-9"
Let $`I\subseteq\mathbb R` be a nonempty open interval. A pair


$$`(R,b)\in C^2(I,O(3))\times C^2(I,\mathbb R^3)`


is a _Cartesian change of description on $`I`_, acting on
$`\gamma\in C^2(I,\mathbb R^3)` by


$$`\widetilde\gamma(t):=R(t)\gamma(t)+b(t),\qquad t\in I.`



:::aocm_links
[Paper, p. 32](/../output/pdf/aocm.pdf#page=32) · {bpref "lean:AOCM.Cartesian.Change"}[`Cartesian.Change`] · {bpref "lean:AOCM.Cartesian.Change.apply"}[`Cartesian.Change.apply`]
:::
::::

::::aocm_block "Definition" "5.10" "Inertial Cartesian change" "paper-5-10"
Let $`I\subseteq\mathbb R` be a nonempty open interval and
$`(R,b)\in C^2(I,O(3))\times C^2(I,\mathbb R^3)`.
The Cartesian change $`(R,b)` is _inertial relative to $`\nabla^0`_
if and only if


$$`\forall \gamma\in\mathscr F_{\nabla^0}(I),\qquad
\bigl(t\mapsto R(t)\gamma(t)+b(t)\bigr)\in\mathscr F_{\nabla^0}(I).`



:::aocm_links
[Paper, p. 32](/../output/pdf/aocm.pdf#page=32) · {bpref "lean:AOCM.Cartesian.Change.IsInertial"}[`Cartesian.Change.IsInertial`]
:::
::::

::::aocm_block "Proposition" "5.11" "Galilean transformations (fixed clock)" "paper-5-11"
Let $`I\subseteq\mathbb R` be a nonempty open interval and
$`(R,b)\in C^2(I,O(3))\times C^2(I,\mathbb R^3)`.
The Cartesian change $`(R,b)` is inertial relative to $`\nabla^0`
if and only if


$$`\exists R_0\in O(3),\ b_0,u_0\in\mathbb R^3,\quad
\forall t\in I,\qquad R(t)=R_0,\quad b(t)=b_0+tu_0.`



:::aocm_links
[Paper, p. 32](/../output/pdf/aocm.pdf#page=32) · {bpref "lean:AOCM.Cartesian.Change.inertial_iff_galilean"}[`Cartesian.Change.inertial_iff_galilean`]
:::
::::

:::aocm_proof
For a free reference history $`\gamma`,


$$`\ddot{\widetilde\gamma}=\ddot R\gamma+2\dot R\dot\gamma+\ddot b.`


At any fixed $`t`, free histories realize arbitrary independent values
of $`\gamma(t)` and $`\dot\gamma(t)`. Subtracting two choices with the same
position gives $`\dot R=0`, and then $`\ddot b=0`.
Integration on $`I` gives the displayed form. Conversely that form
maps every affine history to an affine history.
:::

:::aocm_block "Remark" "" "" ""
The criterion preserves free reference motion within the stated
fixed-clock Cartesian class. It does not assert a symmetry of every
prescribed interaction: translating a fixed spring centre, for example,
changes the force problem. Coordinate covariance instead requires
consistent descriptions of the same law. Temporal, spatial, and inertial
structures are explicit additional data in spacetime treatments
([Malament 2012](/references/#cite-malament2012), Section 4.1); they are not inferred here from
coordinate consistency.
:::

::::aocm_block "Example" "" "Fictitious force (uniformly accelerating frame)" "paper-5-ex2"
Fix $`m>0`, $`0\neq a_*\in\mathbb R^3`, and a nonempty open
interval $`I\subseteq\mathbb R`. For every free reference
history $`\gamma\in\mathscr F_{\nabla^0}(I)`, let
$`\widetilde\gamma(t)=\gamma(t)-\tfrac12a_*t^2`.
Then $`\ddot{\widetilde\gamma}=-a_*`; the change fails
Proposition [5.11](/chapter-5/#paper-5-11).
Using the zero-coefficient reference connection in the transformed description
and the mass metric $`m\langle\,\cdot\,,\,\cdot\,\rangle` assigns the
_effective force_ covector
$`w\mapsto-m\langle a_*,w\rangle`, $`w\in\mathbb R^3`.
It fits every transformed free history although the original
interaction force is zero.

:::aocm_links
[Paper, p. 32](/../output/pdf/aocm.pdf#page=32) · {bpref "lean:AOCM.ReferenceExamples.accelerating_frame"}[`ReferenceExamples.accelerating_frame`] · {bpref "lean:AOCM.IntervalCoordinates.acceleration_sub"}[`IntervalCoordinates.acceleration_sub`]
:::
::::

# Identification with velocity-independent forces
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "5.12" "Velocity-independent force law" "paper-5-12"
Let $`Q` be a configuration manifold and $`D\subseteq\mathcal E_Q`
an evolution domain. An element $`F\in\operatorname{Force}^1(D)` is called a
_velocity-independent force law on $`D`_ if and only if


$$`\begin{gathered}
\forall t\in\mathbb R,\quad\forall q\in Q,\quad
\forall v_q,w_q\in T_qQ,\\
(t,(q,v_q)),\ (t,(q,w_q))\in D
\quad\Longrightarrow\quad
F\bigl((t,(q,v_q))\bigr)=F\bigl((t,(q,w_q))\bigr).
\end{gathered}`



:::aocm_links
[Paper, p. 32](/../output/pdf/aocm.pdf#page=32) · {bpref "lean:AOCM.GeneralizedForceLaw.IsVelocityIndependent"}[`GeneralizedForceLaw.IsVelocityIndependent`]
:::
::::

::::aocm_block "Proposition" "5.13" "Identification with velocity-independent forces" "paper-5-13"
Let $`\mathcal M_{F,i}=(Q,D,g,\nabla_i,F_i)`, $`i=1,2`, be Newtonian
models whose force laws are velocity-independent on $`D`.
Set $`O:=\pi_D(D)` and
$`\Gamma_i:=\Gamma_{g,\nabla_i,F_i}`. Then


$$`\Gamma_1=\Gamma_2
\quad\Longleftrightarrow\quad
\left(\nabla_1|_O=\nabla_2|_O\ \text{ and }\ F_1=F_2\right).`



:::aocm_links
[Paper, p. 33](/../output/pdf/aocm.pdf#page=33) · {bpref "lean:AOCM.MassMetric.velocityIndependent_identification"}[`MassMetric.velocityIndependent_identification`]
:::
::::

:::aocm_proof
The projection $`\pi_D` is open, so $`O` is open in $`Q`.
Suppose $`\Gamma_1=\Gamma_2`, and put $`S:=\nabla_2-\nabla_1`.
Proposition [5.4](/chapter-5/#paper-5-4) and
Theorem [4.13](/chapter-4/#paper-4-13) give, for every
$`z=(t,(q,v_q))\in D`,


$$`F_2(z)-F_1(z)=g_q^\flat\bigl(S_q(v_q,v_q)\bigr).`


Fix $`q\in O`. Choose $`t` such that
$`V:=\{v_q\in T_qQ:(t,(q,v_q))\in D\}` is nonempty.
It is open in $`T_qQ`. Velocity independence and invertibility of
$`g_q^\flat` make $`P:V\to T_qQ`,
$`P(v_q):=S_q(v_q,v_q)`, constant.
For $`b_q\in V` and any $`u_q\in T_qQ`, choose $`\epsilon>0`
small enough that $`b_q\pm\epsilon u_q\in V`. Bilinearity gives


$$`\begin{aligned}
0&=P(b_q+\epsilon u_q)+P(b_q-\epsilon u_q)-2P(b_q)\\
 &=2\epsilon^2S_q(u_q,u_q).
\end{aligned}`


The tensor $`S` is symmetric, so polarization gives $`S_q=0`.
Thus $`S|_O=0`, and the displayed force identity gives $`F_1=F_2`.
Conversely, equal connections on $`O` and equal forces on $`D`
give the same coordinate acceleration at every state of $`D`,
by Theorem [4.13](/chapter-4/#paper-4-13).
:::

:::aocm_block "Remark" "" "" ""
A change of connection contributes a quadratic velocity term.
A velocity-independent force cannot absorb that term on an open
velocity set. The conclusion identifies the connection only on
$`O=\pi_D(D)`, with metric, clock, and configurations fixed.
The unforced antecedent is the connection–geodesic-spray
correspondence of Ambrose, Palais, and Singer (1960), cited through
Bunge's account ([Bunge 1987](/references/#cite-bunge1987sprays), Introduction, p. 127).
:::

::::aocm_block "Example" "" "Rest histories do not identify the connection" "paper-5-ex3"
Let $`Q=\mathbb R` with Cartesian coordinate $`x`,
$`D=\mathbb R\times T\mathbb R`, $`g=dx\otimes dx`, and $`F_0=F_1=0`.
The reference connections specified by


$$`(\nabla_0)_{\partial_x}\partial_x=0,\qquad
(\nabla_1)_{\partial_x}\partial_x=\partial_x`


give, for a history $`\gamma\in C^2(I,Q)` on a nonempty open
interval $`I\subseteq\mathbb R`, the respective coordinate equations


$$`\ddot\xi(t)=0,\qquad
\ddot\xi(t)+\dot\xi(t)^2=0,\qquad \xi:=x\circ\gamma.`


Every constant history is a motion of both models, although
their accelerations differ at every state with nonzero velocity.
Thus _rest histories do not identify the connection_, even when
every configuration is observed. The observed velocities form
$`\{0_q\}` at each $`q`, not an open subset of $`T_q\mathbb R`.

:::aocm_links
[Paper, p. 33](/../output/pdf/aocm.pdf#page=33) · {bpref "lean:AOCM.ReferenceExamples.rest_histories"}[`ReferenceExamples.rest_histories`] · {bpref "lean:AOCM.Cartesian.exists_constant_coefficient_connection"}[`Cartesian.exists_constant_coefficient_connection`]
:::
::::

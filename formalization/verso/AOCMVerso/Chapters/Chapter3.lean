import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "3. Initial States and Determinism" =>
%%%
tag := "chapter-3"
file := "chapter-3"
htmlSplit := .never
number := false
%%%

# Initial data and maximal motion
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "3.1" "Initial state of a motion" "paper-3-1"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model,
$`I\subseteq\mathbb R` a nonempty open interval,
$`\eta\in\operatorname{Mot}_{\mathscr E}(I)`, and
$`z_0=(t_0,s_0)\in D`.
The state $`z_0` is called an _initial state of $`\eta`_
if and only if


$$`t_0\in I,\qquad \eta(t_0)=z_0.`



:::aocm_links
[Paper, p. 18](/../output/pdf/aocm.pdf#page=18) · {bpref "lean:AOCM.EvolutionModel.Motion.HasInitialState"}[`EvolutionModel.Motion.HasInitialState`]
:::
::::

::::aocm_block "Definition" "3.2" "Maximal motion" "paper-3-2"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\eta\in\operatorname{Mot}_{\mathscr E}(I)`.
The motion $`\eta` is _maximal for $`\mathscr E`_ if and only if


$$`\begin{gathered}
\forall J\supseteq I\text{ nonempty open interval},\quad
\forall\widetilde\eta\in\operatorname{Mot}_{\mathscr E}(J),\\
\widetilde\eta|_I=\eta\quad\Longrightarrow\quad J=I.
\end{gathered}`



:::aocm_links
[Paper, p. 18](/../output/pdf/aocm.pdf#page=18) · {bpref "lean:AOCM.EvolutionModel.Motion.IsMaximal"}[`EvolutionModel.Motion.IsMaximal`] · {bpref "lean:AOCM.EvolutionModel.Motion.Extends"}[`EvolutionModel.Motion.Extends`]
:::
::::

::::aocm_block "Theorem" "3.3" "Local determinism: unique maximal motion" "paper-3-3"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model.
For every $`z_0=(t_0,s_0)\in D`, there is a
_unique maximal motion_
$`\eta_{z_0}\in\operatorname{Mot}_{\mathscr E}(I_{z_0})`
having initial state $`z_0`, where $`I_{z_0}\subseteq\mathbb R`
is a nonempty open interval containing $`t_0`.
For every nonempty open interval $`I\subseteq\mathbb R` and every
$`\eta\in\operatorname{Mot}_{\mathscr E}(I)`
having initial state $`z_0`,


$$`I\subseteq I_{z_0},\qquad \eta=\eta_{z_0}|_I.`



:::aocm_links
[Paper, p. 19](/../output/pdf/aocm.pdf#page=19) · {bpref "lean:AOCM.EvolutionModel.existsUnique_maximal_motion"}[`EvolutionModel.existsUnique_maximal_motion`] · {bpref "lean:AOCM.EvolutionModel.exists_maximal_motion_extending_all"}[`EvolutionModel.exists_maximal_motion_extending_all`]
:::
::::

:::aocm_proof
Local existence and the clock identity
(Proposition [2.7](/chapter-2/#paper-2-7)) give a normalized motion
through $`z_0` by shifting an integral curve's parameter.
Take the union $`I_{z_0}` of the domains of all motions
through $`z_0`. This family is nonempty.
Every domain contains $`t_0`, so its union is an open interval.
For two motions through $`z_0`, the set of times in their common
interval where they agree is nonempty, closed by continuity and the
Hausdorff property, and open by local uniqueness. Connectedness of
the interval makes it the entire overlap.
They therefore define a single curve $`\eta_{z_0}` on the union.
The curve is locally one of these $`C^1` motions, hence is a motion.
It extends every motion through $`z_0`. Any extension also belongs
to the defining family, so cannot enlarge the union. This proves
maximality and uniqueness.
This is the maximal-extension construction of
([Teschl 2012](/references/#cite-teschl2012ode), Theorem 2.13).
:::

:::aocm_block "Remark" "" "" ""
The theorem uses only local existence, local uniqueness, and the
clock condition. No configuration interpretation or regularity of the
field is required beyond those assumptions.
:::

::::aocm_block "Definition" "3.4" "Initial state of a configuration motion" "paper-3-4"
Let $`Q` be a configuration manifold, $`\mathscr E=(TQ,D,\Gamma)`
an evolution model with $`\Gamma\in\operatorname{SODE}^1(D)`,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\gamma\in\operatorname{Mot}_{\mathscr E,Q}(I)`.
A state $`z_0=(t_0,(q_0,v_{q_0}))\in D` is an
_initial state of $`\gamma`_ if and only if


$$`t_0\in I,\qquad \gamma(t_0)=q_0,\qquad
\dot\gamma(t_0)=v_{q_0}.`



:::aocm_links
[Paper, p. 19](/../output/pdf/aocm.pdf#page=19) · {bpref "lean:AOCM.Motion.HasInitialState"}[`Motion.HasInitialState`] · {bpref "lean:AOCM.EvolutionModel.configurationMotionEquiv_hasInitialState_iff"}[`EvolutionModel.configurationMotionEquiv_hasInitialState_iff`]
:::
::::

::::aocm_block "Definition" "3.5" "Maximal configuration motion" "paper-3-5"
Let $`Q` be a configuration manifold, $`\mathscr E=(TQ,D,\Gamma)`
an evolution model with $`\Gamma\in\operatorname{SODE}^1(D)`,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\gamma\in\operatorname{Mot}_{\mathscr E,Q}(I)`.
The configuration motion $`\gamma` is _maximal for
$`\mathscr E` relative to $`Q`_ if and only if its time–state
lift $`\ell_\gamma` is maximal for $`\mathscr E`.

:::aocm_links
[Paper, p. 19](/../output/pdf/aocm.pdf#page=19) · {bpref "lean:AOCM.Motion.IsMaximal"}[`Motion.IsMaximal`] · {bpref "lean:AOCM.EvolutionModel.configurationMotionEquiv_isMaximal_iff"}[`EvolutionModel.configurationMotionEquiv_isMaximal_iff`] · {bpref "lean:AOCM.EvolutionModel.configurationMotionEquiv_extends_iff"}[`EvolutionModel.configurationMotionEquiv_extends_iff`] · {bpref "lean:AOCM.Motion.Extends"}[`Motion.Extends`]
:::
::::

::::aocm_block "Theorem" "3.6" "Unique maximal configuration motion" "paper-3-6"
Let $`Q` be a configuration manifold and $`\mathscr E=(TQ,D,\Gamma)`
an evolution model with $`\Gamma\in\operatorname{SODE}^1(D)`.
For every $`z_0=(t_0,(q_0,v_{q_0}))\in D`, there is a unique maximal
configuration motion
$`\gamma_{z_0}\in\operatorname{Mot}_{\mathscr E,Q}(I_{z_0})`
having initial state $`z_0`, where $`I_{z_0}\subseteq\mathbb R` is a
nonempty open interval containing $`t_0`. For every nonempty open
interval $`I\subseteq\mathbb R` and $`\gamma\in\operatorname{Mot}_{\mathscr E,Q}(I)`
having initial state $`z_0`,


$$`I\subseteq I_{z_0},\qquad \gamma=\gamma_{z_0}|_I.`



:::aocm_links
[Paper, p. 19](/../output/pdf/aocm.pdf#page=19) · {bpref "lean:AOCM.EvolutionModel.existsUnique_maximal_configurationMotion"}[`EvolutionModel.existsUnique_maximal_configurationMotion`] · {bpref "lean:AOCM.EvolutionModel.exists_maximal_configurationMotion_extending_all"}[`EvolutionModel.exists_maximal_configurationMotion_extending_all`] · {bpref "lean:AOCM.MechanicalModel.maximalMotion_toEvolutionMotion"}[`MechanicalModel.maximalMotion_toEvolutionMotion`] · {bpref "lean:AOCM.MechanicalModel.maximalInterval_eq_evolution"}[`MechanicalModel.maximalInterval_eq_evolution`]
:::
::::

:::aocm_proof
Let $`\eta_{z_0}` be the unique maximal evolution motion from
Theorem [3.3](/chapter-3/#paper-3-3). Proposition [2.15](/chapter-2/#paper-2-15)
gives $`\gamma_{z_0}:=\pi_D\circ\eta_{z_0}` and
$`\ell_{\gamma_{z_0}}=\eta_{z_0}`.
Thus $`\gamma_{z_0}` has the stated initial state and is maximal.
The lift and its inverse commute with restriction. Every configuration
motion through $`z_0` is therefore a restriction of this one, and any other
maximal configuration motion through $`z_0` must coincide with it.
:::

:::aocm_block "Remark" "" "" ""
Uniqueness concerns exact initial data. The model definition alone
does not imply continuous dependence on those data.
Under suitable regularity, continuous dependence controls
perturbations over suitable finite intervals
([Teschl 2012](/references/#cite-teschl2012ode), Section 2.4); it does not ensure uniformly
accurate long-term prediction. Nor does uniqueness imply stability,
integrability, or invariance under reversal of a motion's time
orientation. These are separate properties, not additional conclusions
of Theorem [3.3](/chapter-3/#paper-3-3). For the broader distinction between a
specified initial-value problem and determinism in physics, see
([Earman 2007](/references/#cite-earman2007), Sections 2.1 and 3.1).
:::

# Regularity and uniqueness
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "3.7" "Norton's dome (scalar extension): nonunique solutions" "paper-3-7"
Let $`I\subseteq\mathbb R` be an open interval with $`0\in I`.
The _scalar initial-value problem_


$$`\ddot r(t)=\sqrt{|r(t)|}\quad(t\in I),\qquad
r(0)=\dot r(0)=0`


has at least two distinct solutions $`r\in C^2(I,\mathbb R)`.

:::aocm_links
[Paper, p. 20](/../output/pdf/aocm.pdf#page=20) · {bpref "lean:AOCM.Norton.acceleration_continuous"}[`Norton.acceleration_continuous`] · {bpref "lean:AOCM.Norton.not_locally_lipschitz"}[`Norton.not_locally_lipschitz`] · {bpref "lean:AOCM.Norton.delayed_regular"}[`Norton.delayed_regular`] · {bpref "lean:AOCM.Norton.delayed_equation"}[`Norton.delayed_equation`] · {bpref "lean:AOCM.Norton.delayed_initial"}[`Norton.delayed_initial`] · {bpref "lean:AOCM.Norton.distinct_delays"}[`Norton.distinct_delays`] · {bpref "lean:AOCM.Norton.nonunique"}[`Norton.nonunique`] · {bpref "lean:AOCM.Norton.deriv_delayed"}[`Norton.deriv_delayed`] · {bpref "lean:AOCM.Norton.deriv_deriv_delayed"}[`Norton.deriv_deriv_delayed`] · {bpref "lean:AOCM.Norton.exists_delayed_ne_of_isOpen"}[`Norton.exists_delayed_ne_of_isOpen`] · {bpref "lean:AOCM.Norton.delayedState_isMIntegralCurve"}[`Norton.delayedState_isMIntegralCurve`] · {bpref "lean:AOCM.Norton.delayedMotion_initial"}[`Norton.delayedMotion_initial`] · {bpref "lean:AOCM.Norton.evolutionField_nonunique"}[`Norton.evolutionField_nonunique`] · {bpref "lean:AOCM.Norton.delayedState_not_eventuallyEq"}[`Norton.delayedState_not_eventuallyEq`] · {bpref "lean:AOCM.Norton.evolutionField_not_hasLocalUniqueness"}[`Norton.evolutionField_not_hasLocalUniqueness`] · {bpref "lean:AOCM.Norton.evolutionField_not_isC1"}[`Norton.evolutionField_not_isC1`] · {bpref "lean:AOCM.Norton.no_model_with_evolutionField"}[`Norton.no_model_with_evolutionField`]
:::
::::

:::aocm_proof
For each $`T\geq0`, define $`r_T:\mathbb R\to\mathbb R` by


$$`r_T(t):=
\begin{cases}
0,&t\leq T,\\[2pt]
(t-T)^4/144,&t>T.
\end{cases}`


For $`t>T`, $`\ddot r_T(t)=(t-T)^2/12=\sqrt{r_T(t)}`.
For $`t<T`, both sides vanish. The value and first two derivatives
match at $`T`, where the equation also holds. Thus $`r_T\in C^2(\mathbb R,\mathbb R)`
and $`r_T(0)=\dot r_T(0)=0`.
The restrictions $`r_0|_I` and $`r_1|_I` solve the initial-value problem.
Since $`I` is open and contains $`0`, it meets $`(0,1)`, where


$$`r_0(t)=t^4/144>0=r_1(t).`


These restrictions are therefore distinct.
:::

:::aocm_block "Remark" "" "" ""
The clock-normalized state equation associated with
Proposition [3.7](/chapter-3/#paper-3-7) has two solution lifts through the same
initial state that disagree on every neighborhood of time zero.
It therefore fails local uniqueness and cannot define an evolution model.
Failure of local Lipschitz continuity alone would not establish this
conclusion; the two solutions do.
:::

:::aocm_block "Remark" "" "" ""
Norton's dome is an ideal surface shaped so that a frictionless point
particle under gravity satisfies the normalized radial equation
$`\ddot r=\sqrt r` near its apex,
where $`r\geq0` measures distance along the surface
([Norton 2003](/references/#cite-norton2003causation), Section 3)([Norton 2008](/references/#cite-norton2008dome), Section 2.1).
The scalar extension to $`\mathbb R` agrees with that equation for
nonnegative solutions and avoids a boundary; it does not describe
an entire physical dome. The dome's curvature diverges at its apex
([Norton 2008](/references/#cite-norton2008dome), Section 3.3, p. 794), so its surface there
also fails the smooth embedded-constraint hypothesis of
Section [11](/chapter-11/). These exclusions do not settle the
physical admissibility of the idealization.
:::

::::aocm_block "Example" "" "Unique evolution without local Lipschitz continuity" "paper-3-ex1"
Let $`S=\mathbb R^2`, $`D=\mathbb R\times S`, and use Cartesian tangent
components to define


$$`\Gamma\bigl((t,(x,y))\bigr):=(1,(0,\sqrt{|x|})).`


For every initial state, its unique clock-normalized solution
through $`(t_0,(x_0,y_0))`, restricted to any interval containing
$`t_0`, is


$$`\eta(t)=\bigl(t,(x_0,y_0+(t-t_0)\sqrt{|x_0|})\bigr).`


Indeed, the first state equation forces $`x` to be constant, and
the second then has constant right-hand side. The formula is defined
for all $`t\in\mathbb R`, so the field has local existence and local
uniqueness and $`(S,D,\Gamma)` is an evolution model.
Nevertheless, its coordinate field is not locally Lipschitz
at any $`(t_0,(0,y_0))\in D`, since the quotient along the
$`x`-direction is
$`1/\sqrt{|x|}`, which is unbounded as $`x\to0`.

:::aocm_links
[Paper, p. 21](/../output/pdf/aocm.pdf#page=21) · {bpref "lean:AOCM.LowRegularity.coordinateField_continuous"}[`LowRegularity.coordinateField_continuous`] · {bpref "lean:AOCM.LowRegularity.trajectory_hasDerivAt"}[`LowRegularity.trajectory_hasDerivAt`] · {bpref "lean:AOCM.LowRegularity.local_integralCurve_eq_trajectory"}[`LowRegularity.local_integralCurve_eq_trajectory`] · {bpref "lean:AOCM.LowRegularity.globalMotion_initial"}[`LowRegularity.globalMotion_initial`] · {bpref "lean:AOCM.LowRegularity.globalMotion_unique"}[`LowRegularity.globalMotion_unique`] · {bpref "lean:AOCM.LowRegularity.continuous_wellPosed_not_isC1"}[`LowRegularity.continuous_wellPosed_not_isC1`] · {bpref "lean:AOCM.LowRegularity.velocity_not_locally_lipschitz"}[`LowRegularity.velocity_not_locally_lipschitz`] · {bpref "lean:AOCM.LowRegularity.velocity_not_locally_lipschitz_at_axis"}[`LowRegularity.velocity_not_locally_lipschitz_at_axis`]
:::
::::

::::aocm_block "Example" "" "Discontinuous field with unique classical motions" "paper-3-ex2"
Let $`S=\mathbb R^2`, $`D=\mathbb R\times S`, and define, in Cartesian
tangent components,


$$`a:\mathbb R\to\mathbb R,\qquad
a(x):=\begin{cases}0,&x=0,\\1,&x\ne0,\end{cases}
\qquad
\Gamma\bigl((t,(x,y))\bigr):=(1,(0,a(x))).`


For each $`(t_0,(x_0,y_0))`, the unique clock-normalized solution through that state is


$$`\eta(t)=\bigl(t,(x_0,y_0+(t-t_0)a(x_0))\bigr),\qquad t\in\mathbb R,`


or its restriction to any interval containing $`t_0`.
Indeed, the first state coordinate is constant and the second has
the constant derivative $`a(x_0)`. These solutions are smooth;
therefore $`(S,D,\Gamma)` is an evolution model although
$`\Gamma` is discontinuous at every state with $`x=0`.

:::aocm_links
[Paper, p. 21](/../output/pdf/aocm.pdf#page=21) · {bpref "lean:AOCM.DiscontinuousEvolution.trajectory_hasDerivAt"}[`DiscontinuousEvolution.trajectory_hasDerivAt`] · {bpref "lean:AOCM.DiscontinuousEvolution.trajectory_contDiff"}[`DiscontinuousEvolution.trajectory_contDiff`] · {bpref "lean:AOCM.DiscontinuousEvolution.globalMotion_initial"}[`DiscontinuousEvolution.globalMotion_initial`] · {bpref "lean:AOCM.DiscontinuousEvolution.globalMotion_unique"}[`DiscontinuousEvolution.globalMotion_unique`] · {bpref "lean:AOCM.DiscontinuousEvolution.field_not_isContinuous"}[`DiscontinuousEvolution.field_not_isContinuous`] · {bpref "lean:AOCM.DiscontinuousEvolution.deterministic_not_continuous"}[`DiscontinuousEvolution.deterministic_not_continuous`] · {bpref "lean:AOCM.DiscontinuousEvolution.rate_not_continuousAt_zero"}[`DiscontinuousEvolution.rate_not_continuousAt_zero`] · {bpref "lean:AOCM.DiscontinuousEvolution.coordinateField_not_continuousAt_axis"}[`DiscontinuousEvolution.coordinateField_not_continuousAt_axis`]
:::
::::

::::aocm_block "Example" "" "Failure of continuous dependence" "paper-3-ex3"
Let $`\mathscr E=(\mathbb R^2,\mathbb R\times\mathbb R^2,\Gamma)` be the model in the
[discontinuous-field example](/chapter-3/#paper-3-ex2).
For $`n\in\mathbb N_{>0}`, put


$$`z_n:=(0,(1/n,0)),\qquad z_*:=(0,(0,0)).`


Its maximal motions satisfy


$$`\begin{aligned}
z_n&\longrightarrow z_*,\\
\eta_{z_n}(1)&=(1,(1/n,1))\longrightarrow(1,(0,1)),\\
\eta_{z_*}(1)&=(1,(0,0))\ne(1,(0,1)).
\end{aligned}`


Thus evaluation of a motion at time $`1` is discontinuous at the
initial state $`z_*`.

:::aocm_links
[Paper, p. 21](/../output/pdf/aocm.pdf#page=21) · {bpref "lean:AOCM.DiscontinuousEvolution.timeOne_not_continuous"}[`DiscontinuousEvolution.timeOne_not_continuous`]
:::
::::

# Completeness and finite-time blow-up
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "3.8" "Completeness" "paper-3-8"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model. For $`z_0\in D`,
let $`I_{z_0}` be the domain of its unique maximal motion from
Theorem [3.3](/chapter-3/#paper-3-3). The model $`\mathscr E` is _complete_
if and only if


$$`\forall z_0\in D,\qquad I_{z_0}=\mathbb R.`



:::aocm_links
[Paper, p. 22](/../output/pdf/aocm.pdf#page=22) · {bpref "lean:AOCM.EvolutionModel.IsComplete"}[`EvolutionModel.IsComplete`] · {bpref "lean:AOCM.EvolutionModel.isComplete_iff_global_motions"}[`EvolutionModel.isComplete_iff_global_motions`] · {bpref "lean:AOCM.EvolutionModel.isConfigurationComplete_iff_isComplete"}[`EvolutionModel.isConfigurationComplete_iff_isComplete`] · {bpref "lean:AOCM.MechanicalModel.isComplete_iff_evolutionComplete"}[`MechanicalModel.isComplete_iff_evolutionComplete`]
:::
::::

:::aocm_block "Remark" "" "" ""
Completeness concerns every initial state and both time directions.
For a second-order field, the lift correspondence makes it equivalent
to existence of every maximal configuration motion on all of $`\mathbb R`.
Global existence does not follow from the evolution-model definition.
:::

:::aocm_block "Remark" "" "" ""
A finite maximal time may reflect a collision excluded from $`D`,
unbounded behavior, or merely the end of the selected time domain.
Under uniform local existence, Proposition [A.8](/chapter-a/#paper-A-8)
gives the relevant test: a finite endpoint is impossible while the
evolution state remains in a compact subset of $`D`.
:::

:::aocm_block "Remark" "" "" ""
Xia's Newtonian five-body construction in three dimensions has a
finite-time singularity without a limiting collision configuration
([Xia 1992](/references/#cite-xia1992noncollision), Introduction). Thus smooth gravitational
dynamics can be locally unique without being complete. The elementary
example below isolates this distinction without the celestial-mechanical
construction.
:::

::::aocm_block "Example" "" "Finite-time blow-up: smooth incomplete dynamics" "paper-3-ex4"
Let $`Q=\mathbb R`, $`D=\mathcal E_Q`, and define the smooth second-order
field in Cartesian tangent components by


$$`\Gamma\bigl((t,(q,v_q))\bigr):=(1,(v_q,2q^3)).`


The tuple $`\mathscr E=(TQ,D,\Gamma)` is an evolution model by
Theorem [2.10](/chapter-2/#paper-2-10). Its configuration equation is
$`\ddot\gamma=2\gamma^3`, and the initial state $`(0,(1,1))`
has the configuration motion


$$`\gamma(t)=\frac{1}{1-t},\qquad t\in(-\infty,1).`


Differentiation verifies the equation and initial data. Moreover,


$$`\lim_{t\to1^-}\gamma(t)=+\infty.`


Thus no continuous extension through $`t=1` exists. Its time–state
lift is maximal, with $`I_{(0,(1,1))}=(-\infty,1)\ne\mathbb R`.

:::aocm_links
[Paper, p. 22](/../output/pdf/aocm.pdf#page=22) · {bpref "lean:AOCM.Blowup.exists_smooth_incomplete_model"}[`Blowup.exists_smooth_incomplete_model`] · {bpref "lean:AOCM.Blowup.history_equation"}[`Blowup.history_equation`] · {bpref "lean:AOCM.Blowup.motion_initialState"}[`Blowup.motion_initialState`] · {bpref "lean:AOCM.Blowup.motion_position"}[`Blowup.motion_position`] · {bpref "lean:AOCM.Blowup.scalar_tendsto_atTop"}[`Blowup.scalar_tendsto_atTop`] · {bpref "lean:AOCM.Blowup.no_continuous_extension"}[`Blowup.no_continuous_extension`] · {bpref "lean:AOCM.Blowup.motion_maximal"}[`Blowup.motion_maximal`] · {bpref "lean:AOCM.Blowup.maximal_interval"}[`Blowup.maximal_interval`]
:::
::::

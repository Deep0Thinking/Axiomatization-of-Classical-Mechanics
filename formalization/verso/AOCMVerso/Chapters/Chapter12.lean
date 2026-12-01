import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "12. Applications" =>
%%%
tag := "chapter-12"
file := "chapter-12"
htmlSplit := .never
number := false
%%%

:::aocm_block "Remark" "" "" ""
The pendulum models exhibit conservative and dissipative motion; the
gravitational models distinguish mass parameters and compare formulations.
Rod forests provide a family of constrained systems. The cart–pendulum
specializes that family, combining several interactions without a new
construction of the dynamics.
:::

# Simple pendulum
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "12.1" "Simple pendulum (Newtonian model)" "paper-12-1"
Let $`m,\ell,g_0>0`, let $`Q=S^1\subset\mathbb R^2`, and let $`h`
be its induced Euclidean metric. Put $`e_2=(0,1)` and
$`U(q):=mg_0\ell\langle q,e_2\rangle`.
The _simple pendulum model_ with parameters $`(m,\ell,g_0)`
is the Newtonian model


$$`\mathcal M_F:=(Q,\mathbb R\times TQ,m\ell^2h,\nabla^h,F),\qquad
F((t,(q,v_q))):=-dU_q.`



:::aocm_links
[Paper, p. 87](/../output/pdf/aocm.pdf#page=87) · {bpref "lean:AOCM.Pendulum.Parameters"}[`Pendulum.Parameters`] · {bpref "lean:AOCM.Pendulum.Parameters.metric"}[`Pendulum.Parameters.metric`] · {bpref "lean:AOCM.Pendulum.Parameters.potential"}[`Pendulum.Parameters.potential`] · {bpref "lean:AOCM.Pendulum.Parameters.mechanicalModel"}[`Pendulum.Parameters.mechanicalModel`]
:::
::::

:::aocm_proof
The metric $`m\ell^2h` is positive definite and smooth, and $`U`
is smooth. Hence its conservative force is $`C^1`, as required
for a Newtonian model.
:::

:::aocm_block "Remark" "" "" ""
The bob has mass $`m` and position $`\ell q` relative to a fixed pivot.
An ideal massless rigid rod restricts it to a vertical circle; gravity
has acceleration $`-g_0e_2`. The metric records the physical speed
$`\ell\|v_q\|`, and the force evaluates gravity on allowed displacements.
This is the rigid-rod pendulum of ([Sussman and Wisdom 2015](/references/#cite-sussmanwisdom2015), Section 1.10.1);
a string that may go slack requires a different model.
:::

::::aocm_block "Definition" "12.2" "Tangent projection on the circle" "paper-12-2"
Using the tangent-vector representation in the
[circle-state example](/chapter-1/#paper-1-ex2), for $`q\in S^1`
the _tangent projection on the circle_ is


$$`P_q:\mathbb R^2\to T_qS^1,\qquad P_qw:=w-\langle q,w\rangle q.`



:::aocm_links
[Paper, p. 87](/../output/pdf/aocm.pdf#page=87) · {bpref "lean:AOCM.Pendulum.projection"}[`Pendulum.projection`] · {bpref "lean:AOCM.Pendulum.projection_apply"}[`Pendulum.projection_apply`] · {bpref "lean:AOCM.Pendulum.projection_existsUnique"}[`Pendulum.projection_existsUnique`]
:::
::::

::::aocm_block "Proposition" "12.3" "Simple pendulum equation (intrinsic form)" "paper-12-3"
Let $`\mathcal M_F` be a [simple pendulum model](/chapter-12/#paper-12-1)
with parameters $`(m,\ell,g_0)`, and let $`I\subseteq\mathbb R` be a nonempty open interval.
For every $`\gamma\in C^2(I,S^1)`,


$$`\begin{gathered}
\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)
\\[2pt]
\Longleftrightarrow\quad
A_{\nabla^h,\gamma}(t)=-\frac{g_0}{\ell}P_{\gamma(t)}e_2
\quad(t\in I).
\end{gathered}`



:::aocm_links
[Paper, p. 87](/../output/pdf/aocm.pdf#page=87) · {bpref "lean:AOCM.Pendulum.Parameters.intrinsic_equation"}[`Pendulum.Parameters.intrinsic_equation`] · {bpref "lean:AOCM.Pendulum.Parameters.potential_configurationDifferential"}[`Pendulum.Parameters.potential_configurationDifferential`] · {bpref "lean:AOCM.Pendulum.Parameters.force_flat_projection"}[`Pendulum.Parameters.force_flat_projection`]
:::
::::

:::aocm_proof
For $`w_q\in T_qS^1`,
$`F\bigl((t,(q,v_q))\bigr)[w_q]=-mg_0\ell\langle e_2,w_q\rangle`.
Raising the index with $`g=m\ell^2h` gives
$`g_q^\sharp(F\bigl((t,(q,v_q))\bigr))=-(g_0/\ell)P_qe_2`.
Apply the force equation in Proposition [4.15](/chapter-4/#paper-4-15).
:::

::::aocm_block "Proposition" "12.4" "Simple pendulum equation (ambient form)" "paper-12-4"
Let $`\mathcal M_F` be a [simple pendulum model](/chapter-12/#paper-12-1)
with parameters $`(m,\ell,g_0)`, and let $`I\subseteq\mathbb R` be a nonempty open interval.
Let $`\eta\in C^1(I,\mathbb R\times TS^1)` have the form
$`\eta(t)=(t,(\gamma(t),w(t)))`, with $`w(t)\in T_{\gamma(t)}S^1`.
Represent $`\gamma,w` in $`\mathbb R^2`; overdots below denote their ordinary
derivatives in $`\mathbb R^2`. Then
$`\eta\in\operatorname{Mot}_{\mathscr E_{\mathcal M_F}}(I)` if and only if,
for every $`t\in I`,


$$`\begin{aligned}
\dot\gamma(t)&=w(t),\\
\dot w(t)&=-\lVert w(t)\rVert^2\gamma(t)
 -\frac{g_0}{\ell}\bigl(e_2-\langle\gamma(t),e_2\rangle\gamma(t)\bigr).
\end{aligned}`



:::aocm_links
[Paper, p. 87](/../output/pdf/aocm.pdf#page=87) · {bpref "lean:AOCM.Pendulum.Parameters.ambient_equation"}[`Pendulum.Parameters.ambient_equation`] · {bpref "lean:AOCM.Pendulum.ambient_acceleration"}[`Pendulum.ambient_acceleration`] · {bpref "lean:AOCM.Pendulum.normal_acceleration"}[`Pendulum.normal_acceleration`] · {bpref "lean:AOCM.Pendulum.Parameters.isMotion_iff_ambient_history"}[`Pendulum.Parameters.isMotion_iff_ambient_history`] · {bpref "lean:AOCM.ReferenceConnection.acceleration_eq_of_difference_eq_zero"}[`ReferenceConnection.acceleration_eq_of_difference_eq_zero`] · {bpref "lean:AOCM.AdmissibleHistory.isMotion_iff_evolution"}[`AdmissibleHistory.isMotion_iff_evolution`] · {bpref "lean:AOCM.Motion.toEvolutionMotion_ofEvolutionMotion"}[`Motion.toEvolutionMotion_ofEvolutionMotion`]
:::
::::

:::aocm_proof
For a $`C^2` history,
$`A_{\nabla^h,\gamma}(t)=P_{\gamma(t)}\ddot\gamma(t)`.
Differentiating $`\langle\gamma(t),\gamma(t)\rangle=1` twice gives
$`\langle\gamma(t),\ddot\gamma(t)\rangle=-\lVert\dot\gamma(t)\rVert^2`.
Together with Proposition [12.3](/chapter-12/#paper-12-3), these identities give
the displayed equations. Conversely, the first equation makes $`\gamma`
a $`C^2` history; projecting the second gives the intrinsic equation.
Proposition [2.15](/chapter-2/#paper-2-15) identifies its
kinematic lift with the evolution motion.
:::

::::aocm_block "Proposition" "12.5" "Simple pendulum equation (angular coordinates)" "paper-12-5"
Let $`\mathcal M_F` be a [simple pendulum model](/chapter-12/#paper-12-1)
with parameters $`(m,\ell,g_0)`, let $`I\subseteq\mathbb R` be a nonempty open interval,
and let
$`\vartheta:\mathcal U\to V\subseteq\mathbb R` be an angle chart, with $`V`
open, so that
$`q=(\sin\vartheta(q),-\cos\vartheta(q))` for $`q\in\mathcal U`.
For $`\gamma\in C^2(I,\mathcal U)`, put
$`\theta:=\vartheta\circ\gamma`. Then


$$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)
\quad\Longleftrightarrow\quad
\ddot\theta=-\frac{g_0}{\ell}\sin\theta.`



:::aocm_links
[Paper, p. 88](/../output/pdf/aocm.pdf#page=88) · {bpref "lean:AOCM.Pendulum.Parameters.angular_equation"}[`Pendulum.Parameters.angular_equation`] · {bpref "lean:AOCM.CircleKinematics.history_acceleration"}[`CircleKinematics.history_acceleration`] · {bpref "lean:AOCM.CircleKinematics.projected_vertical"}[`CircleKinematics.projected_vertical`] · {bpref "lean:AOCM.CircleKinematics.tangent_ne_zero"}[`CircleKinematics.tangent_ne_zero`]
:::
::::

:::aocm_proof
In this chart, $`h=d\vartheta\otimes d\vartheta` and $`U=-mg_0\ell\cos\vartheta`.
The force equation in Proposition [4.15](/chapter-4/#paper-4-15) becomes
$`m\ell^2\ddot\theta=-mg_0\ell\sin\theta`.
:::

::::aocm_block "Proposition" "12.6" "Mechanical-energy conservation (simple pendulum)" "paper-12-6"
Let


$$`\mathcal M_F=(Q,D,g,\nabla,F)`


be a [simple pendulum model](/chapter-12/#paper-12-1) with parameters
$`(m,\ell,g_0)`. Its mechanical energy $`E:D\to\mathbb R`,


$$`E\bigl((t,(q,v_q))\bigr)=\frac12m\ell^2\lVert v_q\rVert^2
                 +mg_0\ell\langle q,e_2\rangle`


is a first integral of $`\mathscr E_{\mathcal M_F}`.

:::aocm_links
[Paper, p. 88](/../output/pdf/aocm.pdf#page=88) · {bpref "lean:AOCM.Pendulum.Parameters.energy_conserved"}[`Pendulum.Parameters.energy_conserved`] · {bpref "lean:AOCM.ReferenceConnection.IsMetricCompatible.scaled"}[`ReferenceConnection.IsMetricCompatible.scaled`] · {bpref "lean:AOCM.Pendulum.Parameters.potential_timeDerivative"}[`Pendulum.Parameters.potential_timeDerivative`]
:::
::::

:::aocm_proof
Since $`m\ell^2` is constant,
$`\nabla^h(m\ell^2h)=m\ell^2\nabla^h h=0`. Apply
Theorem [6.11](/chapter-6/#paper-6-11) to the time-independent
potential $`(t,q)\mapsto U(q)` and zero residual force.
:::

::::aocm_block "Proposition" "12.7" "Completeness (simple pendulum)" "paper-12-7"
For every [simple pendulum model](/chapter-12/#paper-12-1) $`\mathcal M_F`,
the model $`\mathscr E_{\mathcal M_F}` is complete.

:::aocm_links
[Paper, p. 88](/../output/pdf/aocm.pdf#page=88) · {bpref "lean:AOCM.Pendulum.Parameters.complete"}[`Pendulum.Parameters.complete`] · {bpref "lean:AOCM.Pendulum.projection_smooth"}[`Pendulum.projection_smooth`] · {bpref "lean:AOCM.Pendulum.compact_state_container"}[`Pendulum.compact_state_container`] · {bpref "lean:AOCM.Pendulum.Parameters.energy_surface_bounded"}[`Pendulum.Parameters.energy_surface_bounded`] · {bpref "lean:AOCM.Pendulum.Parameters.maximal_interval_eq_top"}[`Pendulum.Parameters.maximal_interval_eq_top`] · {bpref "lean:AOCM.MechanicalModel.isComplete_iff_evolutionComplete"}[`MechanicalModel.isComplete_iff_evolutionComplete`]
:::
::::

:::aocm_proof
Choose parameters $`(m,\ell,g_0)` defining $`\mathcal M_F`.
The associated field is $`C^1`, hence has uniform local existence.
By Proposition [2.15](/chapter-2/#paper-2-15), every maximal
evolution motion is $`\ell_\gamma` for a maximal configuration motion
$`\gamma`. Along $`\gamma`, with conserved energy $`E_0`,


$$`\frac12m\ell^2\lVert\dot\gamma\rVert^2\leq E_0+mg_0\ell.`


The states satisfying this bound form a closed bounded subset of
$`TS^1\subseteq\mathbb R^4`, hence a compact set. Near a finite endpoint of
a maximal time interval, time is bounded as well. The time–state history
would therefore remain in a compact subset of $`\mathbb R\times TS^1`,
contrary to Proposition [A.8](/chapter-a/#paper-A-8). Neither endpoint is finite.
:::

::::aocm_block "Proposition" "12.8" "Vertical rest motions (simple pendulum)" "paper-12-8"
Let $`\mathcal M_F` be a simple pendulum model and $`I\subseteq\mathbb R`
a nonempty open interval. Then


$$`\forall q\in\{-e_2,e_2\},\qquad
[t\mapsto q]\in\operatorname{Mot}_{\mathcal M_F}(I).`



:::aocm_links
[Paper, p. 88](/../output/pdf/aocm.pdf#page=88) · {bpref "lean:AOCM.Pendulum.Parameters.vertical_rest_motion"}[`Pendulum.Parameters.vertical_rest_motion`]
:::
::::

:::aocm_proof
For $`q\in\{-e_2,e_2\}`, the constant history has zero covariant
acceleration and $`P_qe_2=0`. Apply Proposition [12.3](/chapter-12/#paper-12-3).
:::

::::aocm_block "Proposition" "12.9" "Potential-energy extrema (simple pendulum)" "paper-12-9"
Let $`\mathcal M_F` be a simple pendulum model with parameters
$`(m,\ell,g_0)` and potential $`U`. Put $`q_-:=-e_2`, $`q_+:=e_2`.
Then


$$`U(q)>U(q_-)\quad(q\ne q_-),\qquad
U(q)<U(q_+)\quad(q\ne q_+),
\qquad q\in S^1.`



:::aocm_links
[Paper, p. 89](/../output/pdf/aocm.pdf#page=89) · {bpref "lean:AOCM.Pendulum.Parameters.potential_strict_extrema"}[`Pendulum.Parameters.potential_strict_extrema`]
:::
::::

:::aocm_proof
For $`q\in S^1`, $`-1\leq\langle q,e_2\rangle\leq1`.
Equality at either endpoint forces $`q=-e_2` or $`q=e_2`, respectively.
Multiply by $`mg_0\ell>0`.
:::

# Quadratic-drag pendulum
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "12.10" "Quadratic-drag pendulum (Newtonian model)" "paper-12-10"
Let $`g_0,c>0`, let $`h` be the induced metric on $`S^1`, and put
$`e_2=(0,1)`. For $`z=(t,(q,v_q))\in\mathbb R\times TS^1`, set


$$`u_q:=(-q_2,q_1),\qquad \omega(z):=\langle u_q,v_q\rangle.`


The _quadratic-drag pendulum model_ with parameters $`(g_0,c)`
is the Newtonian model


$$`\mathcal M_{F,c}:=(S^1,\mathbb R\times TS^1,h,\nabla^h,F_c),`


where


$$`F_c(z)[w_q]:=-g_0\langle e_2,w_q\rangle
 -c\,\omega(z)|\omega(z)|\langle u_q,w_q\rangle
 \qquad(w_q\in T_qS^1).`



:::aocm_links
[Paper, p. 89](/../output/pdf/aocm.pdf#page=89) · {bpref "lean:AOCM.QuadraticDragPendulum.mechanicalModel"}[`QuadraticDragPendulum.mechanicalModel`] · {bpref "lean:AOCM.QuadraticDragPendulum.ambientApplied_regular"}[`QuadraticDragPendulum.ambientApplied_regular`] · {bpref "lean:AOCM.QuadraticDragPendulum.angularRate_of_lift"}[`QuadraticDragPendulum.angularRate_of_lift`]
:::
::::

:::aocm_proof
The function $`r\mapsto r|r|` is $`C^1`, with derivative
$`2|r|`. Thus $`F_c` is a $`C^1` force law, as required for a
Newtonian model.
:::

:::aocm_block "Remark" "" "" ""
This model adds drag to the simple pendulum with $`m=\ell=1`.
The fixed ideal rod contributes no power; the loss is entirely due
to the prescribed tangential drag.
:::

::::aocm_block "Proposition" "12.11" "Mechanical-energy dissipation (quadratic-drag pendulum)" "paper-12-11"
Let $`\mathcal M_{F,c}` be a quadratic-drag pendulum model with
parameters $`g_0,c>0` and associated field $`\Gamma`. Put


$$`E:\mathbb R\times TS^1\to\mathbb R,\qquad
E((t,(q,v_q))):=\tfrac12\|v_q\|^2+g_0\langle q,e_2\rangle.`


Then


$$`(\Gamma E)(z)=-c|\omega(z)|^3
\qquad(z\in\mathbb R\times TS^1).`



:::aocm_links
[Paper, p. 89](/../output/pdf/aocm.pdf#page=89) · {bpref "lean:AOCM.QuadraticDragPendulum.energy_eq"}[`QuadraticDragPendulum.energy_eq`] · {bpref "lean:AOCM.QuadraticDragPendulum.energy_balance"}[`QuadraticDragPendulum.energy_balance`]
:::
::::

:::aocm_proof
Proposition [6.10](/chapter-6/#paper-6-10) gives
$`(\Gamma E)(z)=-c\omega(z)^2|\omega(z)|`.
:::

::::aocm_block "Proposition" "12.12" "Strict energy loss (quadratic-drag pendulum)" "paper-12-12"
Let $`\mathcal M_{F,c}` be a quadratic-drag pendulum model with
parameters $`(g_0,c)`,
$`\Gamma` its associated field, and
$`E((t,(q,v_q))):=\tfrac12\|v_q\|^2+g_0\langle q,e_2\rangle`.
For every $`z=(t,(q,v_q))\in\mathbb R\times TS^1`,


$$`(\Gamma E)(z)<0\quad\Longleftrightarrow\quad v_q\ne0.`



:::aocm_links
[Paper, p. 89](/../output/pdf/aocm.pdf#page=89) · {bpref "lean:AOCM.QuadraticDragPendulum.energy_rate_nonpos"}[`QuadraticDragPendulum.energy_rate_nonpos`] · {bpref "lean:AOCM.QuadraticDragPendulum.energy_rate_eq_zero_iff"}[`QuadraticDragPendulum.energy_rate_eq_zero_iff`]
:::
::::

:::aocm_proof
The unit vector $`u_q=(-q_2,q_1)` spans $`T_qS^1`, so
$`v_q=\omega(z)u_q`. Apply Proposition [12.11](/chapter-12/#paper-12-11)
and $`c>0`.
:::

::::aocm_block "Proposition" "12.13" "Absence of nonconstant periodic motion (quadratic-drag pendulum)" "paper-12-13"
Let $`\mathcal M_{F,c}` be a quadratic-drag pendulum model and
$`\gamma\in\operatorname{Mot}_{\mathcal M_{F,c}}(\mathbb R)`. Then


$$`\begin{gathered}
\bigl[\exists T>0\ \forall t\in\mathbb R,\quad
(\gamma(t+T),\dot\gamma(t+T))=(\gamma(t),\dot\gamma(t))\bigr]
\\
\Longrightarrow\quad
\exists q\in S^1\ \forall t\in\mathbb R,\quad \gamma(t)=q.
\end{gathered}`



:::aocm_links
[Paper, p. 90](/../output/pdf/aocm.pdf#page=90) · {bpref "lean:AOCM.QuadraticDragPendulum.angularRate_eq_zero_iff"}[`QuadraticDragPendulum.angularRate_eq_zero_iff`] · {bpref "lean:AOCM.QuadraticDragPendulum.energy_eq"}[`QuadraticDragPendulum.energy_eq`] · {bpref "lean:AOCM.QuadraticDragPendulum.energy_balance"}[`QuadraticDragPendulum.energy_balance`] · {bpref "lean:AOCM.QuadraticDragPendulum.powerLoss_eq_zero_iff"}[`QuadraticDragPendulum.powerLoss_eq_zero_iff`] · {bpref "lean:AOCM.QuadraticDragPendulum.configuration_constant_of_periodic_state"}[`QuadraticDragPendulum.configuration_constant_of_periodic_state`]
:::
::::

:::aocm_proof
Proposition [12.12](/chapter-12/#paper-12-12) gives strict loss
away from zero velocity for the time-independent energy. Apply
Theorem [6.13](/chapter-6/#paper-6-13).
:::

:::aocm_block "Remark" "" "" ""
For $`c=0`, the strictness condition fails and the conservative
pendulum is outside this exclusion of nonconstant periodic motion.
:::

# Motion in a prescribed gravitational field
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "12.14" "Prescribed gravitational field (Newtonian model)" "paper-12-14"
Let $`(Q,h)` be a Riemannian configuration manifold,
$`\Phi\in C^2(Q,\mathbb R)`, and $`m,\mu>0`.
The _Newtonian model in the prescribed gravitational field_
$`\Phi`, with inertial mass $`m` and passive gravitational mass
$`\mu`, is


$$`\mathcal M_F:=(Q,\mathbb R\times TQ,mh,\nabla^h,F),\qquad
F((t,(q,v_q))):=-\mu\,d\Phi_q.`



:::aocm_links
[Paper, p. 90](/../output/pdf/aocm.pdf#page=90) · {bpref "lean:AOCM.Gravity.mechanicalModel"}[`Gravity.mechanicalModel`] · {bpref "lean:AOCM.Gravity.force_regular"}[`Gravity.force_regular`] · {bpref "lean:AOCM.scalarDifferential_contMDiffAt_of_succ"}[`scalarDifferential_contMDiffAt_of_succ`]
:::
::::

:::aocm_proof
The positive constant scaling of $`h` is a Riemannian metric, and
$`\Phi\in C^2` makes $`F` a $`C^1` force law.
:::

:::aocm_block "Remark" "" "" ""
Here $`\mu` governs response to the prescribed field. A mass
governing the field's production would enter a separate source law
([Bondi 1957](/references/#cite-bondi1957), p. 423). The prescribed-field model does not supply
such a law.
:::

:::aocm_block "Notation" "" "Metric gradient" ""
For a Riemannian metric $`h` on a smooth manifold $`Q` and a differentiable function
$`\Phi:Q\to\mathbb R`, write
$`\operatorname{grad}_h\Phi(q):=h_q^\sharp(d\Phi_q)`.
:::

::::aocm_block "Proposition" "12.15" "Gravitational acceleration: passive-to-inertial mass ratio" "paper-12-15"
Let $`\mathcal M_F` be a [prescribed-field model](/chapter-12/#paper-12-14)
on $`(Q,h)`, with potential $`\Phi`, inertial mass $`m`, and passive
gravitational mass $`\mu`. Let $`I\subseteq\mathbb R` be a nonempty open interval.
For every $`\gamma\in C^2(I,Q)`,


$$`\begin{gathered}
\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)
\\[2pt]
\Longleftrightarrow\quad
A_{\nabla^h,\gamma}(t)
 =-\frac{\mu}{m}\operatorname{grad}_h\Phi(\gamma(t))\quad(t\in I).
\end{gathered}`



:::aocm_links
[Paper, p. 90](/../output/pdf/aocm.pdf#page=90) · {bpref "lean:AOCM.Gravity.acceleration_equation"}[`Gravity.acceleration_equation`]
:::
::::

:::aocm_proof
The inverse of $`g^\flat=mh^\flat` is $`g^\sharp=m^{-1}h^\sharp`.
Apply the force equation in Proposition [4.15](/chapter-4/#paper-4-15).
:::

::::aocm_block "Proposition" "12.16" "Universality of free fall: mass-ratio criterion" "paper-12-16"
Let


$$`\mathcal M_{F,i}=(Q,D,m_i h,\nabla^h,F_i),\qquad i\in\{1,2\},`


be models of the [prescribed-field definition](/chapter-12/#paper-12-14)
with the same $`h,\Phi` and parameters $`m_i,\mu_i>0`.
Put $`\Gamma_i:=\Gamma_{m_i h,\nabla^h,F_i}`.
For every $`(t,(q,v_q))\in D` with
$`\operatorname{grad}_h\Phi(q)\ne0`,


$$`A_{\nabla^h}^{\Gamma_1}\bigl((t,(q,v_q))\bigr)
 =A_{\nabla^h}^{\Gamma_2}\bigl((t,(q,v_q))\bigr)
\quad\Longleftrightarrow\quad
\frac{\mu_1}{m_1}=\frac{\mu_2}{m_2}.`



:::aocm_links
[Paper, p. 91](/../output/pdf/aocm.pdf#page=91) · {bpref "lean:AOCM.Gravity.universality_iff_ratio"}[`Gravity.universality_iff_ratio`]
:::
::::

:::aocm_proof
Cancel the same nonzero gradient vector in the two acceleration
formulas of Proposition [12.15](/chapter-12/#paper-12-15).
:::

:::aocm_block "Remark" "" "" ""
Where $`d\Phi\ne0`, equality of acceleration fixes only a common
ratio $`\mu/m`; assigning it the value $`1` also uses a normalization
of $`\Phi`. Equal response across bodies is an empirical restriction,
tested, for example, by the MICROSCOPE comparison ([Touboul et al. 2022](/references/#cite-touboul2022microscope)).
:::

# Newtonian two-body gravitation
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "12.17" "Two-body gravitation (Newtonian model)" "paper-12-17"
Let $`G,m_1,m_2>0`, $`Q=(\mathbb R^3)^2`, and $`\kappa:=Gm_1m_2`.
Put


$$`r(q):=q_1-q_2,\qquad
B:=\{(t,q)\in\mathbb R\times Q:r(q)\ne0\},\qquad
U((t,q)):=-\frac{\kappa}{\|r(q)\|}.`


The _Newtonian two-body model_ with parameters $`(G,m_1,m_2)` is


$$`\begin{aligned}
\mathcal M_F&:=(Q,D_B,g,\nabla^0,F),\\
g_q(v_q,w_q)&:=m_1\langle v_1,w_1\rangle+m_2\langle v_2,w_2\rangle,\\
F((t,(q,v_q)))&:=-d_QU((t,q)),
\end{aligned}`


where $`D_B:=\{(t,(q,v_q))\in\mathbb R\times TQ:(t,q)\in B\}`
and $`\nabla^0` is the flat connection.

:::aocm_links
[Paper, p. 91](/../output/pdf/aocm.pdf#page=91) · {bpref "lean:AOCM.TwoBodyGravity.Parameters.mechanicalModel"}[`TwoBodyGravity.Parameters.mechanicalModel`] · {bpref "lean:AOCM.TwoBodyGravity.Parameters.mechanicalModel_force"}[`TwoBodyGravity.Parameters.mechanicalModel_force`] · {bpref "lean:AOCM.TwoBodyGravity.collisionFree_isOpen"}[`TwoBodyGravity.collisionFree_isOpen`] · {bpref "lean:AOCM.TwoBodyGravity.collisionFree_nonempty"}[`TwoBodyGravity.collisionFree_nonempty`]
:::
::::

:::aocm_proof
The collision-free base $`B` is nonempty and open. The potential is
smooth there, so the positive particle metric and its conservative
force define a Newtonian model.
:::

:::aocm_block "Remark" "" "" ""
This model uses the same two mass parameters for inertia and gravitational
coupling; compare the independent response parameters in
Definition [12.14](/chapter-12/#paper-12-14). Its interaction is the standard
Newtonian two-body potential ([Tong ](/references/#cite-tongdynamics), Section 1.3.3).
:::

::::aocm_block "Proposition" "12.18" "Newton's equations (two-body gravity)" "paper-12-18"
Let $`\mathcal M_F` be a Newtonian two-body model with parameters
$`(G,m_1,m_2)`, and put $`\kappa:=Gm_1m_2`. Let
$`\gamma\in\operatorname{Adm}_{D_B}(I)`, where $`I\subseteq\mathbb R`
is a nonempty open interval and $`D_B` is the model's domain. Then


$$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)
\quad\Longleftrightarrow\quad
\begin{cases}
m_1\ddot\gamma_1(t)=-\kappa\dfrac{\gamma_1(t)-\gamma_2(t)}
 {\|\gamma_1(t)-\gamma_2(t)\|^3},\\[6pt]
m_2\ddot\gamma_2(t)=\kappa\dfrac{\gamma_1(t)-\gamma_2(t)}
 {\|\gamma_1(t)-\gamma_2(t)\|^3}
\end{cases}
\quad(t\in I).`



:::aocm_links
[Paper, p. 92](/../output/pdf/aocm.pdf#page=92) · {bpref "lean:AOCM.TwoBodyGravity.Parameters.newton_equations"}[`TwoBodyGravity.Parameters.newton_equations`] · {bpref "lean:AOCM.TwoBodyGravity.Parameters.mechanicalModel_force"}[`TwoBodyGravity.Parameters.mechanicalModel_force`] · {bpref "lean:AOCM.TwoBodyGravity.conservativeForce_apply"}[`TwoBodyGravity.conservativeForce_apply`] · {bpref "lean:AOCM.TwoBodyGravity.potential_differential"}[`TwoBodyGravity.potential_differential`]
:::
::::

:::aocm_proof
For $`w_q\leftrightarrow(w_1,w_2)`, differentiation gives


$$`d_QU((t,q))[w_q]=
\frac{\kappa\langle r(q),w_1-w_2\rangle}{\|r(q)\|^3}.`


The particle Newton equation of Proposition [4.15](/chapter-4/#paper-4-15)
with $`F=-d_QU` yields the two components.
:::

::::aocm_block "Proposition" "12.19" "Legendre transform (two-body gravity)" "paper-12-19"
Let $`\mathcal M_F` be a Newtonian two-body model with parameters
$`(G,m_1,m_2)`, and put $`\kappa:=Gm_1m_2` and $`r(q):=q_1-q_2`.
Let $`L:D_B\to\mathbb R` be its natural Lagrangian,


$$`L((t,(q,v_q)))
 =\tfrac12m_1\|v_1\|^2+\tfrac12m_2\|v_2\|^2
   +\frac{\kappa}{\|r(q)\|}.`


In Euclidean momentum representatives, its Legendre map is


$$`\mathbb F L((t,(q,v_q)))=(t,(q,p_q)),\qquad
p_i=m_iv_i\quad(i=1,2).`



:::aocm_links
[Paper, p. 92](/../output/pdf/aocm.pdf#page=92) · {bpref "lean:AOCM.TwoBodyGravity.Parameters.lagrangian_formula"}[`TwoBodyGravity.Parameters.lagrangian_formula`] · {bpref "lean:AOCM.TwoBodyGravity.Parameters.lagrangian_momentum"}[`TwoBodyGravity.Parameters.lagrangian_momentum`] · {bpref "lean:AOCM.TwoBodyGravity.Parameters.legendreDiffeomorph_apply"}[`TwoBodyGravity.Parameters.legendreDiffeomorph_apply`]
:::
::::

:::aocm_proof
Differentiate $`L` in each velocity component.
:::

::::aocm_block "Proposition" "12.20" "Hamiltonian (two-body gravity)" "paper-12-20"
Let $`\mathcal M_F` be a Newtonian two-body model with parameters
$`G,m_1,m_2>0`, and let $`H:\Omega_B\to\mathbb R` be the Legendre
Hamiltonian of its natural Lagrangian, where


$$`\Omega_B:=\{(t,(q,p_q))\in\mathbb R\times T^*((\mathbb R^3)^2):q_1\ne q_2\}.`


In Euclidean momentum representatives,


$$`H((t,(q,p_q)))
 =\frac{\|p_1\|^2}{2m_1}+\frac{\|p_2\|^2}{2m_2}
   -\frac{Gm_1m_2}{\|q_1-q_2\|}.`



:::aocm_links
[Paper, p. 92](/../output/pdf/aocm.pdf#page=92) · {bpref "lean:AOCM.TwoBodyGravity.Parameters.hamiltonian_formula"}[`TwoBodyGravity.Parameters.hamiltonian_formula`]
:::
::::

:::aocm_proof
Substitute $`v_i=p_i/m_i`, from Proposition [12.19](/chapter-12/#paper-12-19),
into $`p_q[v_q]-L((t,(q,v_q)))`.
:::

::::aocm_block "Proposition" "12.21" "Motion correspondence (two-body gravity)" "paper-12-21"
Let $`\mathcal M_F=(Q,D_B,g,\nabla^0,F)` be a
[Newtonian two-body model](/chapter-12/#paper-12-17), with
natural Lagrangian $`L` and Hamiltonian $`H`. Put
$`\mathcal M_L:=(Q,D_B,L)` and $`\mathcal M_H:=(Q,\Omega_B,H)`.
For every nonempty open interval $`I\subseteq\mathbb R`,
$`\operatorname{Mot}_{\mathcal M_F}(I)=\operatorname{Mot}_{\mathcal M_L}(I)`.
The phase lift


$$`\gamma\longmapsto\sigma_\gamma,\qquad
\sigma_\gamma(t):=
\bigl(\gamma(t),g_{\gamma(t)}^\flat(\dot\gamma(t))\bigr),`


is a bijection from this common family to
$`\operatorname{Mot}_{\mathcal M_H}(I)`.
Its inverse is $`\sigma\mapsto\rho_Q\circ\sigma`.

:::aocm_links
[Paper, p. 93](/../output/pdf/aocm.pdf#page=93) · {bpref "lean:AOCM.TwoBodyGravity.Parameters.stationary_iff_motion"}[`TwoBodyGravity.Parameters.stationary_iff_motion`] · {bpref "lean:AOCM.TwoBodyGravity.Parameters.motion_iff_hamiltonian"}[`TwoBodyGravity.Parameters.motion_iff_hamiltonian`] · {bpref "lean:AOCM.TwoBodyGravity.Parameters.hamiltonian_reconstruct"}[`TwoBodyGravity.Parameters.hamiltonian_reconstruct`]
:::
::::

:::aocm_proof
The constant particle metric has Levi–Civita connection $`\nabla^0`.
The smooth potential and the domains $`D_B,\Omega_B` meet
Theorem [10.30](/chapter-10/#paper-10-30), which supplies the equality
of configuration-motion sets and the stated phase correspondence.
:::

::::aocm_block "Proposition" "12.22" "Mechanical-energy conservation (two-body gravity)" "paper-12-22"
Fix $`G,m_1,m_2>0`, and let $`\mathcal M_F` be the corresponding
[Newtonian two-body model](/chapter-12/#paper-12-17).
Its mechanical energy $`E:D_B\to\mathbb R`,


$$`E((t,(q,v_q)))=\tfrac12m_1\|v_1\|^2+\tfrac12m_2\|v_2\|^2
 -\frac{Gm_1m_2}{\|q_1-q_2\|},`


is a first integral of $`\mathscr E_{\mathcal M_F}`.

:::aocm_links
[Paper, p. 93](/../output/pdf/aocm.pdf#page=93) · {bpref "lean:AOCM.TwoBodyGravity.potential_timeDerivative"}[`TwoBodyGravity.potential_timeDerivative`] · {bpref "lean:AOCM.TwoBodyGravity.Parameters.energy_formula"}[`TwoBodyGravity.Parameters.energy_formula`] · {bpref "lean:AOCM.TwoBodyGravity.Parameters.energy_conserved"}[`TwoBodyGravity.Parameters.energy_conserved`]
:::
::::

:::aocm_proof
The constant mass metric is compatible with $`\nabla^0`, the potential
is independent of time, and $`F=-d_QU`. Apply
Theorem [6.11](/chapter-6/#paper-6-11) with zero residual force.
:::

:::aocm_block "Remark" "" "" ""
The domain excludes collisions. The correspondence holds on that
domain and supplies neither a collision rule nor completeness of motion.
:::

# Rod forests
%%%
number := false
htmlSplit := .never
%%%

## Constraint geometry
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "12.23" "Rooted rail–rod geometry" "paper-12-23"
A tuple $`\mathfrak T=(r,e,\mathsf p,\ell,a)` is a
_rooted rail–rod geometry_ if and only if


$$`\begin{gathered}
r\in\mathbb N_{>0},\qquad e\in\mathbb N,\\
\mathsf p=(\mathsf p_j)_{0\leq j<e},\qquad
 \mathsf p_j\in\{0,\ldots,r+j-1\}\quad(0\leq j<e),\\
\ell=(\ell_j)_{0\leq j<e}\in(0,\infty)^e,\qquad
 a=(a_i)_{0\leq i<r}\in(\mathbb R^2)^r.
\end{gathered}`



:::aocm_links
[Paper, p. 93](/../output/pdf/aocm.pdf#page=93) · {bpref "lean:AOCM.RodForest.Geometry"}[`RodForest.Geometry`]
:::
::::

:::aocm_block "Remark" "" "" ""
Write $`a_i=(a_i^Y,a_i^Z)`. Particle $`i<r` lies on the fixed rail
$`\{(s,a_i^Y,a_i^Z):s\in\mathbb R\}`.
Rod $`j`, of length $`\ell_j`, joins particle $`\mathsf p_j`
to particle $`r+j`. The rods are massless and rigid, their joints
permit all directions, and no other positional constraint is imposed.
The parent always precedes its child. Hence the rods form rooted trees,
one rail-supported root per tree; branches are allowed. For example,
several rods may share the same parent. Closed rod loops and an additional
rail attached to a child require a different rank argument.
:::

::::aocm_block "Definition" "12.24" "Rail–rod constraint map" "paper-12-24"
Let $`\mathfrak T=(r,e,\mathsf p,\ell,a)` be a rooted rail–rod
geometry. Put $`n:=r+e`, $`M:=(\mathbb R^3)^n`, and
$`a_i=(a_i^Y,a_i^Z)`. For $`x=(x_i)_{i=0}^{n-1}\in M`, write
$`x_i=(X_i,Y_i,Z_i)` and set


$$`d_j(x):=x_{r+j}-x_{\mathsf p_j},\qquad k:=2r+e.`


Its _rail–rod constraint map_ $`c:M\to\mathbb R^k` is


$$`c(x):=\left(
 (Y_i-a_i^Y,Z_i-a_i^Z)_{i<r},
 \left(\frac{\|d_j(x)\|^2-\ell_j^2}{2}\right)_{j<e}
 \right).`



:::aocm_links
[Paper, p. 94](/../output/pdf/aocm.pdf#page=94) · {bpref "lean:AOCM.RodForest.Geometry.equations"}[`RodForest.Geometry.equations`] · {bpref "lean:AOCM.RodForest.Geometry.equations_eq_zero_iff"}[`RodForest.Geometry.equations_eq_zero_iff`] · {bpref "lean:AOCM.RodForest.Geometry.scalarDerivative"}[`RodForest.Geometry.scalarDerivative`]
:::
::::

:::aocm_block "Remark" "" "" ""
Ambient Cartesian coordinates keep the rail and rod equations in one
constraint map. Its derivative tests whether an instantaneous particle
velocity respects those constraints. The tangent and dual
representations use the
[canonical vector-space identifications](/chapter-1/#prereq-tangent-map).
:::

::::aocm_block "Proposition" "12.25" "Rod-forest constraint regularity" "paper-12-25"
Let $`\mathfrak T=(r,e,\mathsf p,\ell,a)` be a rooted rail–rod
geometry, and let $`c:(\mathbb R^3)^{r+e}\to\mathbb R^{2r+e}` be its constraint map.
Then $`0` is a regular value of the smooth map $`c`:


$$`\forall x\in c^{-1}(\{0\}),\qquad
\operatorname{rank}Dc_x=2r+e.`



:::aocm_links
[Paper, p. 94](/../output/pdf/aocm.pdf#page=94) · {bpref "lean:AOCM.RodForest.Geometry.equations_regular"}[`RodForest.Geometry.equations_regular`]
:::
::::

:::aocm_proof
The components of $`c` are polynomials. For
$`y=((b_i^Y,b_i^Z)_{i<r},(s_j)_{j<e})`, define recursively


$$`w_i:=(0,b_i^Y,b_i^Z)\quad(i<r),\qquad
w_{r+j}:=w_{\mathsf p_j}+\frac{s_j}{\|d_j(x)\|^2}d_j(x)\quad(j<e).`


The parent order and $`\|d_j(x)\|=\ell_j>0` make this well defined.
The rail and rod components of $`Dc_x[w]` are respectively
$`(b_i^Y,b_i^Z)` and
$`\langle d_j(x),w_{r+j}-w_{\mathsf p_j}\rangle=s_j`.
Thus $`Dc_x[w]=y`.
:::

::::aocm_block "Definition" "12.26" "Rod-forest configuration manifold" "paper-12-26"
Let $`\mathfrak T=(r,e,\mathsf p,\ell,a)` be a rooted rail–rod
geometry with constraint map $`c:M\to\mathbb R^{2r+e}`, where
$`M=(\mathbb R^3)^{r+e}`, and assume $`c^{-1}(\{0\})\ne\varnothing`.
Its _rod-forest configuration manifold_ is


$$`Q:=c^{-1}(\{0\})`


with the regular-level smooth structure and inclusion $`i:Q\hookrightarrow M`.

:::aocm_links
[Paper, p. 94](/../output/pdf/aocm.pdf#page=94) · {bpref "lean:AOCM.RodForest.Geometry.exists_configuration"}[`RodForest.Geometry.exists_configuration`] · {bpref "lean:AOCM.RodForest.Geometry.configuration"}[`RodForest.Geometry.configuration`] · {bpref "lean:AOCM.RodForest.Geometry.constraint"}[`RodForest.Geometry.constraint`] · {bpref "lean:AOCM.RodForest.Geometry.constraintEquations"}[`RodForest.Geometry.constraintEquations`]
:::
::::

::::aocm_block "Proposition" "12.27" "Rod-forest tangent spaces" "paper-12-27"
Let $`Q` be a rod-forest configuration manifold with constraint
map $`c:M\to\mathbb R^{2r+e}` and inclusion $`i:Q\hookrightarrow M`.
Then


$$`T_qi(T_qQ)=\ker Dc_{i(q)}\qquad(q\in Q).`



:::aocm_links
[Paper, p. 94](/../output/pdf/aocm.pdf#page=94) · {bpref "lean:AOCM.ConstraintEquations.tangent_eq_kernel"}[`ConstraintEquations.tangent_eq_kernel`] · {bpref "lean:AOCM.RodForest.Geometry.constraintEquations_function"}[`RodForest.Geometry.constraintEquations_function`]
:::
::::

:::aocm_proof
Apply the regular-level theorem to
Proposition [12.25](/chapter-12/#paper-12-25).
:::

::::aocm_block "Proposition" "12.28" "Rod-forest degrees of freedom" "paper-12-28"
For a rod-forest configuration manifold $`Q` with $`r` roots and
$`e` rods,


$$`\dim Q=r+2e.`



:::aocm_links
[Paper, p. 94](/../output/pdf/aocm.pdf#page=94) · {bpref "lean:AOCM.RodForest.Geometry.configuration_dim"}[`RodForest.Geometry.configuration_dim`]
:::
::::

:::aocm_proof
The regular-level dimension is $`3(r+e)-(2r+e)=r+2e`.
:::

## Mechanical data and model
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "12.29" "Rod-forest mechanical data" "paper-12-29"
Let $`\mathfrak T=(r,e,\mathsf p,\ell,a)` be a rooted rail–rod
geometry, with $`n=r+e`, ambient vector space $`M=(\mathbb R^3)^n`, and
constraint map $`c`. For an open $`B\subseteq\mathbb R\times M`, put


$$`A_B:=\{(t,(x,u))\in\mathbb R\times TM:(t,x)\in B\}.`


A tuple $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` is a choice of
_rod-forest mechanical data_ if and only if


$$`\begin{gathered}
m=(m_i)_{i<n}\in(0,\infty)^n,\qquad
\eta=(\eta_i)_{i<n}\in[0,\infty)^n,\\
U\in C^\infty(B,\mathbb R),\qquad W\in C^\infty(A_B,M^*),\\
(t_*,x_*)\in B,\qquad c(x_*)=0.
\end{gathered}`


The covectors in $`M^*` are identified with the cotangent fibers
of $`M` by its Cartesian trivialization.

:::aocm_links
[Paper, p. 95](/../output/pdf/aocm.pdf#page=95) · {bpref "lean:AOCM.RodForest.MechanicalData"}[`RodForest.MechanicalData`]
:::
::::

:::aocm_block "Remark" "" "" ""
The rod forest specifies geometric constraints, whereas $`U`, $`W`
and $`\eta` specify applied interactions. Interactions between
particles in different trees are allowed; they add forces, not rod
constraints. Ideal reactions will be derived from the holonomic
Newtonian principle.
:::

:::aocm_block "Remark" "" "" ""
The witness $`(t_*,x_*)` ensures that the admitted base domain meets
the constraint manifold. Separate nonemptiness of these sets would
not ensure this. The witness is an admitted configuration, not a
prescribed motion or an equilibrium.
:::

::::aocm_block "Definition" "12.30" "Rod-forest evolution domain" "paper-12-30"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with geometry $`\mathfrak T=(r,e,\mathsf p,\ell,a)`
and constraint map $`c:M\to\mathbb R^{2r+e}`, $`M=(\mathbb R^3)^{r+e}`.
Let $`Q=c^{-1}(\{0\})` and $`i:Q\hookrightarrow M` be its
regular-level manifold and inclusion.
Its _rod-forest evolution domain_ is


$$`D_\vartheta:=\{(t,(q,v_q))\in\mathbb R\times TQ:(t,i(q))\in B\}.`



:::aocm_links
[Paper, p. 95](/../output/pdf/aocm.pdf#page=95) · {bpref "lean:AOCM.RodForest.MechanicalData.baseDomain"}[`RodForest.MechanicalData.baseDomain`] · {bpref "lean:AOCM.RodForest.MechanicalData.domain"}[`RodForest.MechanicalData.domain`] · {bpref "lean:AOCM.RodForest.MechanicalData.admitted_nonempty"}[`RodForest.MechanicalData.admitted_nonempty`]
:::
::::

:::aocm_proof
The witness lies on the zero level, so $`Q` is nonempty.
The map $`(t,(q,v_q))\mapsto(t,i(q))` is smooth; its inverse image
of $`B` is open. If $`i(q_*)=x_*`, then
$`(t_*,(q_*,0_{q_*}))\in D_\vartheta`. Thus $`D_\vartheta` is an
evolution domain.
:::

::::aocm_block "Definition" "12.31" "Rod forest (holonomic Newtonian model)" "paper-12-31"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with $`n` particles, and let $`i:Q\hookrightarrow M=(\mathbb R^3)^n`
be its regular-level inclusion.
Its _rod-forest model_ is the holonomic Newtonian model


$$`\mathcal M_{C,\vartheta}:=(M,h,Q,i,D_\vartheta,\widetilde F),\qquad
h_x(u,w):=\sum_{i<n}m_i\langle u_i,w_i\rangle,`


where, for $`z=(t,(q,v_q))\in D_\vartheta`, $`x=i(q)` and
$`u=T_qi[v_q]`,


$$`\widetilde F(z)[w]
 :=-d_MU((t,x))[w]-\sum_{i<n}\eta_i\langle u_i,w_i\rangle
       +W((t,(x,u)))[w].`


Here $`w\in T_xM\cong M`, and $`d_MU` is the time-slice
differential from the
[time-slice notation](/chapter-6/#conv-time-slice-derivatives).

:::aocm_links
[Paper, p. 95](/../output/pdf/aocm.pdf#page=95) · {bpref "lean:AOCM.RodForest.MechanicalData.ambientMetric"}[`RodForest.MechanicalData.ambientMetric`] · {bpref "lean:AOCM.RodForest.MechanicalData.ambientApplied"}[`RodForest.MechanicalData.ambientApplied`] · {bpref "lean:AOCM.RodForest.MechanicalData.mechanicalModel"}[`RodForest.MechanicalData.mechanicalModel`] · {bpref "lean:AOCM.RodForest.MechanicalData.potentialDecomposition"}[`RodForest.MechanicalData.potentialDecomposition`]
:::
::::

:::aocm_proof
The positive masses make $`h` smooth and positive definite.
The regular-level inclusion is an embedding. The potential derivative,
drag, driving covector and tangent map are smooth on the declared
domains; hence the displayed tuple is a holonomic Newtonian
model.
:::

## Motion, reactions, and energy
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "12.32" "Rod-forest initial-state representation" "paper-12-32"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with $`r` roots, $`e` rods, inclusion $`i:Q\hookrightarrow M`,
and constraint map $`c:M\to\mathbb R^{2r+e}`. For $`t_0\in\mathbb R`, $`x_0,u_0\in M`, assume


$$`(t_0,x_0)\in B,\qquad c(x_0)=0,\qquad Dc_{x_0}[u_0]=0.`


Then


$$`\exists!\,(q_0,v_{q_0})\in TQ,\qquad
(t_0,(q_0,v_{q_0}))\in D_\vartheta,\quad
i(q_0)=x_0,\quad T_{q_0}i[v_{q_0}]=u_0.`



:::aocm_links
[Paper, p. 96](/../output/pdf/aocm.pdf#page=96) · {bpref "lean:AOCM.RodForest.MechanicalData.existsUnique_initialState"}[`RodForest.MechanicalData.existsUnique_initialState`]
:::
::::

:::aocm_proof
The inclusion is injective with image $`c^{-1}(\{0\})`.
Its tangent map is injective with image $`\ker Dc_{x_0}`, by
Proposition [12.27](/chapter-12/#paper-12-27). Base-domain membership gives
the asserted admitted state.
:::

::::aocm_block "Theorem" "12.33" "Rod-forest initial-value problem" "paper-12-33"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with $`r` roots and $`e` rods. Let
$`\mathcal M_{C,\vartheta}` be its holonomic
Newtonian model, with inclusion $`i:Q\hookrightarrow M` and
constraint map $`c:M\to\mathbb R^{2r+e}`.
For $`t_0\in\mathbb R`, $`x_0,u_0\in M`, assume


$$`(t_0,x_0)\in B,\qquad c(x_0)=0,\qquad Dc_{x_0}[u_0]=0.`


There is a unique maximal motion
$`\gamma\in\operatorname{Mot}_{\mathcal M_{C,\vartheta}}(I)`,
$`t_0\in I`, satisfying


$$`(i\circ\gamma)(t_0)=x_0,\qquad
\frac{d}{dt}(i\circ\gamma)(t_0)=u_0.`



:::aocm_links
[Paper, p. 96](/../output/pdf/aocm.pdf#page=96) · {bpref "lean:AOCM.RodForest.MechanicalData.existsUnique_initialState"}[`RodForest.MechanicalData.existsUnique_initialState`] · {bpref "lean:AOCM.RodForest.MechanicalData.unique_maximal_ideal_motion"}[`RodForest.MechanicalData.unique_maximal_ideal_motion`]
:::
::::

:::aocm_proof
Proposition [12.32](/chapter-12/#paper-12-32) supplies the unique intrinsic
initial state. Apply Theorem [11.19](/chapter-11/#paper-11-19).
:::

::::aocm_block "Proposition" "12.34" "Rod-forest constraint Hessian" "paper-12-34"
Let $`\vartheta` be rod-forest mechanical data with geometry
$`\mathfrak T=(r,e,\mathsf p,\ell,a)` and constraint map $`c:M\to\mathbb R^{2r+e}`,
$`M=(\mathbb R^3)^{r+e}`. For every $`x,u\in M`,


$$`D^2c_x[u,u]=
\bigl((0,0)_{i<r},(\|u_{r+j}-u_{\mathsf p_j}\|^2)_{j<e}\bigr).`



:::aocm_links
[Paper, p. 96](/../output/pdf/aocm.pdf#page=96) · {bpref "lean:AOCM.RodForest.MechanicalData.constraint_curvature"}[`RodForest.MechanicalData.constraint_curvature`] · {bpref "lean:AOCM.RodForest.MechanicalData.jacobian_second_derivative"}[`RodForest.MechanicalData.jacobian_second_derivative`]
:::
::::

:::aocm_proof
Differentiate the linear rail components and the quadratic rod
components twice.
:::

::::aocm_block "Proposition" "12.35" "Rod-forest constraint Gram matrix" "paper-12-35"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with $`r` roots, $`e` rods, $`n=r+e`,
$`M=(\mathbb R^3)^n`, constraint map $`c:M\to\mathbb R^{2r+e}`,
and $`\mathsf M:=\operatorname{diag}(m_0I_3,\ldots,m_{n-1}I_3)`.
For $`x\in c^{-1}(\{0\})`, set
$`J_x:=Dc_x`, $`S_x:=J_x\mathsf M^{-1}J_x^{\mathsf T}`. Then


$$`\zeta^{\mathsf T}S_x\zeta>0
\qquad(\zeta\in\mathbb R^{2r+e}\setminus\{0\}).`



:::aocm_links
[Paper, p. 96](/../output/pdf/aocm.pdf#page=96) · {bpref "lean:AOCM.ConstraintEquations.gram_positive"}[`ConstraintEquations.gram_positive`] · {bpref "lean:AOCM.RodForest.Geometry.exists_configuration_of_equations"}[`RodForest.Geometry.exists_configuration_of_equations`] · {bpref "lean:AOCM.RodForest.MechanicalData.gram_positive"}[`RodForest.MechanicalData.gram_positive`] · {bpref "lean:AOCM.RodForest.MechanicalData.gram_cartesian"}[`RodForest.MechanicalData.gram_cartesian`]
:::
::::

:::aocm_proof
Proposition [12.25](/chapter-12/#paper-12-25) makes $`J_x^{\mathsf T}`
injective. The mass matrix is positive definite, so
$`\zeta^{\mathsf T}S_x\zeta
=(J_x^{\mathsf T}\zeta)^{\mathsf T}\mathsf M^{-1}(J_x^{\mathsf T}\zeta)>0`.
:::

::::aocm_block "Definition" "12.36" "Rod-forest reaction multipliers" "paper-12-36"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data, $`\mathfrak T=(r,e,\mathsf p,\ell,a)`, with model
$`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`
and constraint map $`c:M\to\mathbb R^{2r+e}`.
Put $`n=r+e` and
$`\mathsf M:=\operatorname{diag}(m_0I_3,\ldots,m_{n-1}I_3)`.
Its _rod-forest reaction multipliers_ form the map


$$`\lambda:D_\vartheta\to\mathbb R^{2r+e},\qquad
\lambda(z):=-(J_x\mathsf M^{-1}J_x^{\mathsf T})^{-1}
 \bigl(J_x\mathsf M^{-1}f_z+D^2c_x[u,u]\bigr),`


where $`z=(t,(q,v_q))`, $`x=i(q)`, $`u=T_qi[v_q]`,
$`J_x=Dc_x`, and $`f_z\in M` is determined by
$`\widetilde F(z)[w]=\langle f_z,w\rangle` for every $`w\in M`.

:::aocm_links
[Paper, p. 97](/../output/pdf/aocm.pdf#page=97) · {bpref "lean:AOCM.RodForest.MechanicalData.multipliers"}[`RodForest.MechanicalData.multipliers`] · {bpref "lean:AOCM.RodForest.MechanicalData.multipliers_formula"}[`RodForest.MechanicalData.multipliers_formula`] · {bpref "lean:AOCM.RodForest.MechanicalData.multipliers_cartesian"}[`RodForest.MechanicalData.multipliers_cartesian`]
:::
::::

::::aocm_block "Proposition" "12.37" "Rod-forest reaction reconstruction" "paper-12-37"
Let $`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`
be a rod-forest model with $`r` roots, $`e` rods, constraint map $`c:M\to\mathbb R^{2r+e}`
and reaction multipliers $`\lambda:D_\vartheta\to\mathbb R^{2r+e}`.
Let $`I\subseteq\mathbb R` be a nonempty open interval.
For an ideal motion $`\gamma\in\operatorname{Mot}_{\mathcal M_{C,\vartheta}}(I)`,
its reaction $`R_\gamma(t)\in T^*_{i(\gamma(t))}M` satisfies


$$`R_\gamma(t)[w]=
\langle\lambda(\ell_\gamma(t)),Dc_{i(\gamma(t))}[w]\rangle
\qquad(t\in I,\ w\in M).`



:::aocm_links
[Paper, p. 97](/../output/pdf/aocm.pdf#page=97) · {bpref "lean:AOCM.RodForest.MechanicalData.reaction_formula"}[`RodForest.MechanicalData.reaction_formula`] · {bpref "lean:AOCM.RodForest.MechanicalData.reaction_cartesian"}[`RodForest.MechanicalData.reaction_cartesian`] · {bpref "lean:AOCM.RodForest.MechanicalData.reaction_unique_cartesian"}[`RodForest.MechanicalData.reaction_unique_cartesian`]
:::
::::

:::aocm_proof
Theorem [11.31](/chapter-11/#paper-11-31) gives the ambient Newton
equation with the reaction reconstructed from
Definition [12.36](/chapter-12/#paper-12-36).
Proposition [11.14](/chapter-11/#paper-11-14) identifies this reaction
with $`R_\gamma`.
:::

::::aocm_block "Proposition" "12.38" "Rod-forest equations of motion" "paper-12-38"
Let $`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`
be a rod-forest model with $`r` roots, $`e` rods, $`n=r+e`,
masses $`(m_j)_{j<n}`, constraint map $`c:M\to\mathbb R^{2r+e}`,
and multipliers $`\lambda:D_\vartheta\to\mathbb R^{2r+e}`.
Put $`\mathsf M:=\operatorname{diag}(m_0I_3,\ldots,m_{n-1}I_3)`,
and, for $`z\in D_\vartheta`, define $`f_z\in M` by
$`\widetilde F(z)[w]=\langle f_z,w\rangle` for every $`w\in M`.
For a nonempty open interval $`I\subseteq\mathbb R` and
$`\gamma\in\operatorname{Adm}_{D_\vartheta}(I)`, put $`\beta=i\circ\gamma`.
Then


$$`\gamma\in\operatorname{Mot}_{\mathcal M_{C,\vartheta}}(I)
\quad\Longleftrightarrow\quad
\forall t\in I,\quad \ddot\beta(t)=\mathsf M^{-1}
 \bigl(f_{\ell_\gamma(t)}+Dc_{\beta(t)}^{\mathsf T}\lambda(\ell_\gamma(t))\bigr).`



:::aocm_links
[Paper, p. 97](/../output/pdf/aocm.pdf#page=97) · {bpref "lean:AOCM.RodForest.MechanicalData.motion_iff_cartesian_newton"}[`RodForest.MechanicalData.motion_iff_cartesian_newton`]
:::
::::

:::aocm_proof
For an ideal motion, substitute Proposition [12.37](/chapter-12/#paper-12-37)
into the ambient Newton equation. Conversely, the displayed equation
gives that law with reaction
$`w\mapsto\langle\lambda(\ell_\gamma(t)),Dc_{\beta(t)}[w]\rangle`,
which annihilates the tangent space by Proposition [12.27](/chapter-12/#paper-12-27).
:::

::::aocm_block "Definition" "12.39" "Rod-forest mechanical energy" "paper-12-39"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with $`n` particles and inclusion $`i:Q\hookrightarrow M=(\mathbb R^3)^n`.
Its _rod-forest mechanical energy_ is


$$`E:D_\vartheta\to\mathbb R,\qquad
E((t,(q,v_q))):=\tfrac12\sum_{j<n}m_j\|(T_qi[v_q])_j\|^2+U((t,i(q))).`



:::aocm_links
[Paper, p. 97](/../output/pdf/aocm.pdf#page=97) · {bpref "lean:AOCM.RodForest.MechanicalData.energy"}[`RodForest.MechanicalData.energy`] · {bpref "lean:AOCM.RodForest.MechanicalData.energy_formula"}[`RodForest.MechanicalData.energy_formula`]
:::
::::

::::aocm_block "Proposition" "12.40" "Rod-forest energy balance" "paper-12-40"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with $`n` particles and model
$`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`.
Let $`E:D_\vartheta\to\mathbb R` be its mechanical energy.
For every nonempty open interval $`I\subseteq\mathbb R` and every
$`\gamma\in\operatorname{Mot}_{\mathcal M_{C,\vartheta}}(I)`, put
$`\beta:=i\circ\gamma`. Then, for every $`t\in I`,


$$`\frac{d}{dt}(E\circ\ell_\gamma)(t)
 =\partial_tU((t,\beta(t)))
  +W((t,(\beta(t),\dot\beta(t))))[\dot\beta(t)]
  -\sum_{i<n}\eta_i\|\dot\beta_i(t)\|^2.`



:::aocm_links
[Paper, p. 97](/../output/pdf/aocm.pdf#page=97) · {bpref "lean:AOCM.RodForest.MechanicalData.residual_power"}[`RodForest.MechanicalData.residual_power`] · {bpref "lean:AOCM.RodForest.MechanicalData.energy_balance_on_motion"}[`RodForest.MechanicalData.energy_balance_on_motion`] · {bpref "lean:AOCM.RodForest.MechanicalData.reaction_power_zero"}[`RodForest.MechanicalData.reaction_power_zero`]
:::
::::

:::aocm_proof
Apply Proposition [6.10](/chapter-6/#paper-6-10) to the induced metric
and potential $`(t,q)\mapsto U((t,i(q)))`.
The chain rule gives the conservative-force decomposition; evaluation
of the residual covector on velocity gives the displayed power.
Ideal reactions have zero power because
$`Dc_{\beta(t)}[\dot\beta(t)]=0`.
:::

::::aocm_block "Proposition" "12.41" "Rod-forest work balance" "paper-12-41"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with $`n` particles, model
$`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`,
and mechanical energy $`E:D_\vartheta\to\mathbb R`.
Put $`A_B:=\{(t,(x,u))\in\mathbb R\times TM:(t,x)\in B\}`.
Let $`W_{\mathrm{in}},W_{\mathrm{out}}\in C^1(A_B,M^*)` satisfy
$`W=W_{\mathrm{in}}-W_{\mathrm{out}}`.
For $`z=(t,(q,v_q))\in D_\vartheta`, put $`x:=i(q)`,
$`u:=T_qi[v_q]`, and


$$`\begin{aligned}
P_{\mathrm{in}}(z)&:=W_{\mathrm{in}}((t,(x,u)))[u],&
P_{\mathrm{out}}(z)&:=W_{\mathrm{out}}((t,(x,u)))[u],\\
P_U(z)&:=\partial_tU((t,x)),&
\delta(z)&:=\sum_{j<n}\eta_j\|u_j\|^2.
\end{aligned}`


For every nonempty open interval $`I\subseteq\mathbb R`,
$`\gamma\in\operatorname{Mot}_{\mathcal M_{C,\vartheta}}(I)`, and
$`a,b\in I` with $`a<b`,


$$`\begin{aligned}
\mathcal W_{P_{\mathrm{out}}}[\ell_\gamma;a,b]
={}&\mathcal W_{P_{\mathrm{in}}}[\ell_\gamma;a,b]
   +\mathcal W_{P_U}[\ell_\gamma;a,b]\\
 &+E(\ell_\gamma(a))-E(\ell_\gamma(b))
   -\mathcal W_\delta[\ell_\gamma;a,b].
\end{aligned}`



:::aocm_links
[Paper, p. 98](/../output/pdf/aocm.pdf#page=98) · {bpref "lean:AOCM.RodForest.MechanicalData.work_balance"}[`RodForest.MechanicalData.work_balance`] · {bpref "lean:AOCM.RodForest.MechanicalData.parameterWork_eq_ambient"}[`RodForest.MechanicalData.parameterWork_eq_ambient`]
:::
::::

:::aocm_proof
Proposition [12.40](/chapter-12/#paper-12-40) and the drive decomposition give
the energy derivative $`(P_U+P_{\mathrm{in}}-P_{\mathrm{out}}-\delta)
\circ\ell_\gamma`. The power functions are continuous by the
supplied regularity. Integrate on $`[a,b]`.
:::

::::aocm_block "Proposition" "12.42" "Rod-forest passive cyclic work bound" "paper-12-42"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with model
$`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`
and mechanical energy $`E:D_\vartheta\to\mathbb R`.
Put $`A_B:=\{(t,(x,u))\in\mathbb R\times TM:(t,x)\in B\}`.
Let $`W_{\mathrm{in}},W_{\mathrm{out}}\in C^1(A_B,M^*)` satisfy
$`W=W_{\mathrm{in}}-W_{\mathrm{out}}`.
For a nonempty open interval $`I\subseteq\mathbb R`,
$`\gamma\in\operatorname{Mot}_{\mathcal M_{C,\vartheta}}(I)`, and
$`a,b\in I` with $`a<b`, put $`\beta:=i\circ\gamma`.
If $`E(\ell_\gamma(a))=E(\ell_\gamma(b))`, then


$$`\int_a^b (W_{\mathrm{out}}-W_{\mathrm{in}})
 ((t,(\beta(t),\dot\beta(t))))[\dot\beta(t)]\,dt
 \leq\int_a^b\partial_tU((t,\beta(t)))\,dt.`



:::aocm_links
[Paper, p. 98](/../output/pdf/aocm.pdf#page=98) · {bpref "lean:AOCM.RodForest.MechanicalData.net_work_le_parameter_of_energy_eq"}[`RodForest.MechanicalData.net_work_le_parameter_of_energy_eq`]
:::
::::

:::aocm_proof
The drag coefficients satisfy $`\eta_j\geq0`, so
$`\sum_j\eta_j\|\dot\beta_j(t)\|^2\geq0`.
Apply Proposition [12.41](/chapter-12/#paper-12-41) and discard the
nonnegative integrated loss.
:::

::::aocm_block "Proposition" "12.43" "Rod-forest rest criterion" "paper-12-43"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with model
$`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`.
Let $`I\subseteq\mathbb R` be a nonempty open interval and $`q\in Q` satisfy
$`(t,i(q))\in B` for every $`t\in I`.
Assume


$$`W((t,(i(q),0)))\circ T_qi=0\qquad(t\in I).`


For the constant history $`\gamma_q:I\to Q`, $`\gamma_q(t):=q`,


$$`\gamma_q\in\operatorname{Mot}_{\mathcal M_{C,\vartheta}}(I)
\quad\Longleftrightarrow\quad
d_MU((t,i(q)))\circ T_qi=0\quad(t\in I).`



:::aocm_links
[Paper, p. 98](/../output/pdf/aocm.pdf#page=98) · {bpref "lean:AOCM.RodForest.MechanicalData.equilibriumOn_iff_critical"}[`RodForest.MechanicalData.equilibriumOn_iff_critical`]
:::
::::

:::aocm_proof
The history is admitted and has zero velocity and covariant
acceleration. Drag and the induced drive vanish there.
The intrinsic Newton equation is therefore exactly the stated
vanishing of the restricted potential differential.
:::

## Forced Lagrangian and Hamiltonian correspondence
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "12.44" "Rod-forest residual force" "paper-12-44"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data, with regular-level inclusion
$`i:Q\hookrightarrow M=(\mathbb R^3)^n`.
Its _rod-forest residual force_ is the covector family
$`F_{\rm res}(z)\in T_q^*Q`, for $`z=(t,(q,v_q))\in D_\vartheta`,
defined by


$$`F_{\rm res}(z)[w_q]
 :=-\sum_{j<n}\eta_j\langle u_j,(T_qi[w_q])_j\rangle
       +W((t,(i(q),u)))[T_qi[w_q]],
\qquad u:=T_qi[v_q],\quad w_q\in T_qQ.`



:::aocm_links
[Paper, p. 99](/../output/pdf/aocm.pdf#page=99) · {bpref "lean:AOCM.RodForest.MechanicalData.residual"}[`RodForest.MechanicalData.residual`] · {bpref "lean:AOCM.RodForest.MechanicalData.ambientResidual"}[`RodForest.MechanicalData.ambientResidual`]
:::
::::

::::aocm_block "Definition" "12.45" "Rod-forest natural Lagrangian" "paper-12-45"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with model
$`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`.
Put $`g:=i^*h`. Its _rod-forest natural Lagrangian_
$`L:D_\vartheta\to\mathbb R` is defined by


$$`L((t,(q,v_q))):=\tfrac12g_q(v_q,v_q)-U((t,i(q)))
 \qquad((t,(q,v_q))\in D_\vartheta).`



:::aocm_links
[Paper, p. 99](/../output/pdf/aocm.pdf#page=99) · {bpref "lean:AOCM.RodForest.MechanicalData.lagrangian"}[`RodForest.MechanicalData.lagrangian`]
:::
::::

::::aocm_block "Definition" "12.46" "Rod-forest natural Hamiltonian" "paper-12-46"
Let $`\vartheta=(\mathfrak T,m,B,U,\eta,W,t_*,x_*)` be rod-forest
mechanical data with model
$`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`.
Put $`g:=i^*h` and
$`\Omega_\vartheta:=\{(t,(q,p_q)):(t,i(q))\in B\}\subseteq\mathbb R\times T^*Q`.
Its _rod-forest natural Hamiltonian_
$`H:\Omega_\vartheta\to\mathbb R` is defined by


$$`H((t,(q,p_q)))
 :=\tfrac12p_q[g_q^\sharp(p_q)]+U((t,i(q)))
 \qquad((t,(q,p_q))\in\Omega_\vartheta).`



:::aocm_links
[Paper, p. 99](/../output/pdf/aocm.pdf#page=99) · {bpref "lean:AOCM.RodForest.MechanicalData.hamiltonian"}[`RodForest.MechanicalData.hamiltonian`]
:::
::::

:::aocm_block "Remark" "" "" ""
The natural functions $`L` and $`H` are accompanied by the
same transported residual force. Setting that force to zero recovers
the ordinary stationary-action and Hamiltonian notions; omitting it
for damped or driven data would change the mechanical
problem. The associated model $`\mathscr E_{\mathcal M_{C,\vartheta}}` retains both terms.
The virtual-work identity and its Legendre transport agree with the
forced formulations in ([Marsden and West 2001](/references/#cite-marsdenwest2001), Sections 3.1.1–3.1.3).
:::

::::aocm_block "Definition" "12.47" "Forced Hamiltonian motion (rod forests)" "paper-12-47"
Let $`\vartheta` be rod-forest mechanical data with model
$`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`,
induced metric $`g:=i^*h`, natural Hamiltonian
$`H:\Omega_\vartheta\to\mathbb R`, and residual force
$`F_{\rm res}(z)\in T_{\pi_{D_\vartheta}(z)}^*Q`, $`z\in D_\vartheta`.
Let $`I\subseteq\mathbb R` be a nonempty open interval.
An admissible phase history
$`\sigma\in\operatorname{Adm}^{\mathrm{ph}}_{\Omega_\vartheta}(I)`,
written $`\sigma(t)=(q_t,p_t)`, is a _forced Hamiltonian motion
of $`\vartheta`_ if and only if


$$`\begin{gathered}
\forall t\in I,\qquad
\omega_Q|_{\sigma(t)}(\dot\sigma(t),\cdot)
=d_{\mathcal P_Q}H((t,\sigma(t)))
 -F_{\rm res}((t,(q_t,g_{q_t}^\sharp(p_t))))\circ T_{\sigma(t)}\rho_Q.
\end{gathered}`


These histories form $`\operatorname{Mot}^{\mathrm{fH}}_\vartheta(I)`.

:::aocm_links
[Paper, p. 99](/../output/pdf/aocm.pdf#page=99) · {bpref "lean:AOCM.Hamiltonian.IsForcedMotion"}[`Hamiltonian.IsForcedMotion`] · {bpref "lean:AOCM.Hamiltonian.forcedField"}[`Hamiltonian.forcedField`] · {bpref "lean:AOCM.Hamiltonian.externalWork"}[`Hamiltonian.externalWork`] · {bpref "lean:AOCM.Lagrangian.Branch.phaseForce"}[`Lagrangian.Branch.phaseForce`]
:::
::::

::::aocm_block "Theorem" "12.48" "Newtonian–Lagrangian–Hamiltonian correspondence (forced rod forests)" "paper-12-48"
Let $`\vartheta` be rod-forest mechanical data with model
$`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`.
Fix a nonempty open
interval $`I\subseteq\mathbb R` and
$`\gamma\in\operatorname{Adm}_{D_\vartheta}(I)`. Let
$`L:D_\vartheta\to\mathbb R`, $`H:\Omega_\vartheta\to\mathbb R`, and
$`F_{\rm res}\in\operatorname{Force}^1(D_\vartheta)` be its natural
Lagrangian, natural Hamiltonian, and residual force. Put $`g:=i^*h`,
$`p(t):=g_{\gamma(t)}^\flat(\dot\gamma(t))\in T_{\gamma(t)}^*Q` and
$`\sigma(t):=(\gamma(t),p(t))`.
For a configuration chart $`\varphi:\mathcal U\to\mathcal V\subseteq\mathbb R^d`,
$`d=\dim Q`, with $`(D_\vartheta)_{\mathcal U}\ne\varnothing`, put


$$`\begin{aligned}
L_\varphi&:=L\circ\widehat\varphi^{-1}:\widehat{(D_\vartheta)}_\varphi\to\mathbb R,\\
(F_{\rm res})_{\varphi,a}(z)
 &:=F_{\rm res}(z)[\partial_{x^a}|_q],\qquad q:=\pi_{D_\vartheta}(z),
\end{aligned}`


for $`z\in(D_\vartheta)_{\mathcal U}` and $`a=1,\ldots,d`.
The following conditions are equivalent:

(i) $`\gamma\in\operatorname{Mot}_{\mathcal M_{C,\vartheta}}(I)`.

(ii) For every configuration chart $`\varphi:\mathcal U\to\mathcal V`
and every nonempty open chart interval $`J\subseteq I` with
$`\gamma(J)\subseteq\mathcal U`, put
$`\xi:=\varphi\circ(\gamma|_J)`. Then, for $`t\in J` and
$`a=1,\ldots,\dim Q`, the forced Euler–Lagrange equations hold:


$$`\frac{d}{dt}L_{\varphi,u^a}((t,(\xi(t),\dot\xi(t))))
 -L_{\varphi,x^a}((t,(\xi(t),\dot\xi(t))))
 =(F_{\rm res})_{\varphi,a}(\ell_\gamma(t)).`



(iii) For every $`[a,b]\subset I`, $`a<b`, and every admissible
fixed-endpoint variation $`V` of $`\gamma` on $`[a,b]`, the
Lagrange–d'Alembert identity holds:


$$`\left.\frac{d}{d\varepsilon}\right|_0
 \mathcal A_{L,[a,b]}[t\mapsto V((\varepsilon,t))]
 +\int_a^b F_{\rm res}(\ell_\gamma(t))
     [\partial_\varepsilon V((0,t))]\,dt=0.`



(iv) $`\sigma\in\operatorname{Mot}^{\mathrm{fH}}_\vartheta(I)`.

:::aocm_links
[Paper, p. 100](/../output/pdf/aocm.pdf#page=100) · {bpref "lean:AOCM.RodForest.MechanicalData.ideal_iff_forcedEulerLagrange"}[`RodForest.MechanicalData.ideal_iff_forcedEulerLagrange`] · {bpref "lean:AOCM.RodForest.MechanicalData.ideal_iff_lagrangeDAlembert"}[`RodForest.MechanicalData.ideal_iff_lagrangeDAlembert`] · {bpref "lean:AOCM.RodForest.MechanicalData.ideal_iff_forcedHamiltonian"}[`RodForest.MechanicalData.ideal_iff_forcedHamiltonian`]
:::
::::

:::aocm_proof
The intrinsic force is the sum of the negative differential of the
restricted potential and $`F_{\rm res}`. In the coordinate expansion
used in Theorem [9.20](/chapter-9/#paper-9-20), retaining this residual on
the right gives (i)$`\Longleftrightarrow`(ii).
The first-variation computation in Theorem [9.12](/chapter-9/#paper-9-12),
with the displayed virtual-work integral added, gives
(ii)$`\Longleftrightarrow`(iii); compactly supported chart variations
and the fundamental lemma give the reverse implication.
The velocity Hessian of $`L` is $`g`. The Legendre map is therefore
$`(t,(q,v_q))\mapsto(t,(q,g_q^\flat(v_q)))`, with inverse using
$`g_q^\sharp`. In the cotangent chart $`\varphi_{\mathrm{cot}}`, put


$$`H_\varphi((t,(x,p))):=
H\bigl((t,\varphi_{\mathrm{cot}}^{-1}((x,p)))\bigr).`


Definition [12.47](/chapter-12/#paper-12-47)
is $`\dot\xi^a=H_{\varphi,p_a}`,
$`\dot\varpi_a=-H_{\varphi,x^a}+(F_{\rm res})_{\varphi,a}`.
The Legendre identities from Theorem [10.27](/chapter-10/#paper-10-27)
therefore give (ii)$`\Longleftrightarrow`(iv).
:::

::::aocm_block "Proposition" "12.49" "Forced phase-motion correspondence (rod forests)" "paper-12-49"
Let $`\vartheta` be rod-forest mechanical data with model
$`\mathcal M_{C,\vartheta}=(M,h,Q,i,D_\vartheta,\widetilde F)`,
and put $`g:=i^*h`. For every nonempty open interval $`I\subseteq\mathbb R`,
the maps


$$`\begin{aligned}
\operatorname{Mot}_{\mathcal M_{C,\vartheta}}(I)
 &\longrightarrow\operatorname{Mot}^{\mathrm{fH}}_\vartheta(I),
&\gamma&\longmapsto[t\mapsto(\gamma(t),g_{\gamma(t)}^\flat(\dot\gamma(t)))],\\
\operatorname{Mot}^{\mathrm{fH}}_\vartheta(I)
 &\longrightarrow\operatorname{Mot}_{\mathcal M_{C,\vartheta}}(I),
&\sigma&\longmapsto\rho_Q\circ\sigma
\end{aligned}`


are inverse bijections.

:::aocm_links
[Paper, p. 101](/../output/pdf/aocm.pdf#page=101) · {bpref "lean:AOCM.RodForest.MechanicalData.forcedHamiltonian_reconstruct_unique"}[`RodForest.MechanicalData.forcedHamiltonian_reconstruct_unique`] · {bpref "lean:AOCM.RodForest.MechanicalData.forcedHamiltonian_history_bijection"}[`RodForest.MechanicalData.forcedHamiltonian_history_bijection`]
:::
::::

:::aocm_proof
Theorem [12.48](/chapter-12/#paper-12-48) gives the forward map.
For $`\sigma\in\operatorname{Mot}^{\mathrm{fH}}_\vartheta(I)`, write
$`\sigma(t)=(\gamma(t),p(t))`.
The cotangent-coordinate form of its law gives
$`\dot\gamma=g^\sharp p`. The right-hand side is $`C^1`, so
$`\gamma\in C^2(I,Q)`. Phase admissibility gives
$`\ell_\gamma(I)\subseteq D_\vartheta`. The momentum equation and that theorem give
the ideal motion law. The maps are inverse because $`g^\flat` and
$`g^\sharp` are inverse.
:::

# Cart–pendulum
%%%
number := false
htmlSplit := .never
%%%

## Geometry and mechanical model
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "12.50" "Cart–pendulum parameter tuple" "paper-12-50"
A tuple
$`\chi=(b,\ell,m,g_0,G,k,s,k_s,\ell_s,\eta,A,\omega)`
is a _cart–pendulum parameter tuple_ if and only if


$$`\begin{gathered}
(b,G,k_s,\ell_s,\omega)\in(0,\infty)^5,\qquad
g_0\in[0,\infty),\quad A\in\mathbb R,\\
\ell=(\ell_j)_{j=0}^2\in(0,\infty)^3,\qquad
m=(m_i)_{i=0}^4\in(0,\infty)^5,\\
k=(k_i)_{i=0}^1\in(0,\infty)^2,\qquad
s=(s_i)_{i=0}^1\in\mathbb R^2,\qquad
\eta=(\eta_i)_{i=0}^4\in[0,\infty)^5.
\end{gathered}`



:::aocm_links
[Paper, p. 101](/../output/pdf/aocm.pdf#page=101) · {bpref "lean:AOCM.CartChainBenchmark.Parameters"}[`CartChainBenchmark.Parameters`]
:::
::::

:::aocm_block "Remark" "" "" ""
Particles $`0,1` are carts on horizontal rails separated by $`b`.
Three rigid rods join particles in the order
$`0`–$`2`–$`3`–$`4`. Each cart has a ground spring
with stiffness $`k_i` and center $`s_i`; another spring joins
particles $`1,4`. Uniform gravity, pair gravitation, viscous drag
and the horizontal drive $`A\cos(\omega t)` complete the applied
interactions. The masses below serve both inertia and gravitation.
The model omits cart rotation, wheel inertia, rod mass and contact;
rail and joint reactions are ideal.
:::

::::aocm_block "Definition" "12.51" "Cart–pendulum geometry" "paper-12-51"
Let $`\chi` be a cart–pendulum parameter tuple with rail separation
$`b` and rod lengths $`\ell=(\ell_0,\ell_1,\ell_2)`.
Its _cart–pendulum geometry_ is the rooted rail–rod geometry


$$`\mathfrak T_\chi:=(2,3,(0,2,3),\ell,((0,0),(b,0))).`



:::aocm_links
[Paper, p. 101](/../output/pdf/aocm.pdf#page=101) · {bpref "lean:AOCM.CartChainBenchmark.forestGeometry"}[`CartChainBenchmark.forestGeometry`]
:::
::::

::::aocm_block "Definition" "12.52" "Cart–pendulum configuration manifold" "paper-12-52"
Let $`\chi` be a cart–pendulum parameter tuple and
$`c:(\mathbb R^3)^5\to\mathbb R^7` the constraint map of $`\mathfrak T_\chi`.
Its _cart–pendulum configuration manifold_ is


$$`Q:=c^{-1}(\{0\}),`


with the regular-level smooth structure and inclusion
$`i:Q\hookrightarrow(\mathbb R^3)^5`.

:::aocm_links
[Paper, p. 101](/../output/pdf/aocm.pdf#page=101) · {bpref "lean:AOCM.CartChainBenchmark.forestGeometry"}[`CartChainBenchmark.forestGeometry`] · {bpref "lean:AOCM.CartChainBenchmark.forestGeometry_equations"}[`CartChainBenchmark.forestGeometry_equations`] · {bpref "lean:AOCM.CartChainBenchmark.forestGeometry_restingPosition"}[`CartChainBenchmark.forestGeometry_restingPosition`] · {bpref "lean:AOCM.RodForest.Geometry.exists_configuration"}[`RodForest.Geometry.exists_configuration`]
:::
::::

:::aocm_proof
Let $`b>0` and $`\ell_0,\ell_1,\ell_2>0` be the rail separation
and rod lengths in $`\chi`. The configuration


$$`\bigl(0,be_2,-\ell_0e_3,-(\ell_0+\ell_1)e_3,
 -(\ell_0+\ell_1+\ell_2)e_3\bigr)`


belongs to $`c^{-1}(\{0\})`. Proposition [12.25](/chapter-12/#paper-12-25)
supplies the regular-level smooth structure.
:::

::::aocm_block "Proposition" "12.53" "Cart–pendulum degrees of freedom" "paper-12-53"
For every cart–pendulum configuration manifold $`Q`,


$$`\dim Q=8.`



:::aocm_links
[Paper, p. 102](/../output/pdf/aocm.pdf#page=102) · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData_dimension"}[`CartChainBenchmark.Parameters.forestData_dimension`]
:::
::::

:::aocm_proof
Proposition [12.28](/chapter-12/#paper-12-28) gives $`r+2e=2+2\cdot3=8`.
:::

::::aocm_block "Definition" "12.54" "Cart–pendulum potential" "paper-12-54"
Let $`\chi=(b,\ell,m,g_0,G,k,s,k_s,\ell_s,\eta,A,\omega)`
be a cart–pendulum parameter tuple. Put $`M:=(\mathbb R^3)^5`, write
$`x_i=(X_i,Y_i,Z_i)` for $`x=(x_0,\ldots,x_4)\in M`, and set


$$`O:=\{x\in M:x_i\ne x_j\text{ whenever }i\ne j\}.`


The _cart–pendulum potential_ is the function
$`V:O\to\mathbb R` defined by


$$`\begin{aligned}
V(x):={}&g_0\sum_{i=0}^4m_iZ_i
 +\frac12\sum_{i=0}^1k_i(X_i-s_i)^2\\
&+\frac{k_s}{2}(\|x_4-x_1\|-\ell_s)^2
 -\sum_{0\leq i<j\leq4}\frac{Gm_im_j}{\|x_i-x_j\|}.
\end{aligned}`



:::aocm_links
[Paper, p. 102](/../output/pdf/aocm.pdf#page=102) · {bpref "lean:AOCM.CartChainBenchmark.Parameters.potentialValue"}[`CartChainBenchmark.Parameters.potentialValue`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.ambientPotential"}[`CartChainBenchmark.Parameters.ambientPotential`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.potentialValue_contDiffAt"}[`CartChainBenchmark.Parameters.potentialValue_contDiffAt`]
:::
::::

::::aocm_block "Definition" "12.55" "Cart–pendulum mechanical data" "paper-12-55"
Let $`\chi=(b,\ell,m,g_0,G,k,s,k_s,\ell_s,\eta,A,\omega)`
be a cart–pendulum parameter tuple, with geometry $`\mathfrak T_\chi`
and potential $`V:O\to\mathbb R`.
Its _cart–pendulum mechanical data_ is


$$`\vartheta_\chi:=(\mathfrak T_\chi,m,\mathbb R\times O,U,\eta,W,0,x_*),`


where


$$`\begin{aligned}
U((t,x))&:=V(x),\\
W((t,(x,u)))[w]&:=A\cos(\omega t)\langle e_1,w_0\rangle,\\
x_*&:=\bigl(0,be_2,-\ell_0e_3,-(\ell_0+\ell_1)e_3,
 -(\ell_0+\ell_1+\ell_2)e_3\bigr).
\end{aligned}`


Here $`(t,(x,u))\in A_{\mathbb R\times O}`, $`w\in(\mathbb R^3)^5`, and
$`e_1,e_2,e_3` are the standard basis of $`\mathbb R^3`.

:::aocm_links
[Paper, p. 102](/../output/pdf/aocm.pdf#page=102) · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData"}[`CartChainBenchmark.Parameters.forestData`] · {bpref "lean:AOCM.CartChainBenchmark.collisionFree_isOpen"}[`CartChainBenchmark.collisionFree_isOpen`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.restingPosition_collisionFree"}[`CartChainBenchmark.Parameters.restingPosition_collisionFree`] · {bpref "lean:AOCM.CartChainBenchmark.forestGeometry_restingPosition"}[`CartChainBenchmark.forestGeometry_restingPosition`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.potentialValue_contDiffAt"}[`CartChainBenchmark.Parameters.potentialValue_contDiffAt`] · {bpref "lean:AOCM.Particles.harmonicDrive_onStates_smooth"}[`Particles.harmonicDrive_onStates_smooth`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData_equations"}[`CartChainBenchmark.Parameters.forestData_equations`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData_applied"}[`CartChainBenchmark.Parameters.forestData_applied`]
:::
::::

:::aocm_proof
Let $`c:(\mathbb R^3)^5\to\mathbb R^7` be the constraint map of $`\mathfrak T_\chi`.
The collision-free set $`O` is open. Every pair difference is nonzero
there, so its norm and reciprocal norm are smooth. Thus $`V`, $`U`
and $`W` have the regularity required in
Definition [12.29](/chapter-12/#paper-12-29).
The entries of $`x_*` are distinct because $`b,\ell_0,\ell_1,\ell_2>0`;
moreover $`c(x_*)=0`. Hence $`(0,x_*)\in\mathbb R\times O` is an admitted
witness, and the tuple is rod-forest mechanical data.
:::

::::aocm_block "Definition" "12.56" "Cart–pendulum (holonomic Newtonian model)" "paper-12-56"
Let $`\chi` be a cart–pendulum parameter tuple, with masses $`m`,
drag coefficients $`\eta`, and drive parameters $`(A,\omega)`.
Let $`i:Q\hookrightarrow M=(\mathbb R^3)^5` and $`V:O\to\mathbb R` be its
configuration inclusion and potential.
Its _cart–pendulum model_ is the rod-forest model


$$`\mathcal M_{C,\vartheta_\chi}
=(M,h,Q,i,D_{\vartheta_\chi},\widetilde F),`


whose components are


$$`\begin{aligned}
D_{\vartheta_\chi}&=\{(t,(q,v_q))\in\mathbb R\times TQ:i(q)\in O\},\\
h_x(u,w)&=\sum_{j=0}^4m_j\langle u_j,w_j\rangle
\qquad(x,u,w\in M),
\end{aligned}`




$$`\begin{aligned}
\widetilde F((t,(q,v_q)))[w]
={}&-dV_{i(q)}[w]-\sum_{j=0}^4\eta_j
 \langle(T_qi[v_q])_j,w_j\rangle\\
&+A\cos(\omega t)\langle e_1,w_0\rangle
\qquad((t,(q,v_q))\in D_{\vartheta_\chi},\ w\in M).
\end{aligned}`


Here tangent vectors to $`M` are identified with Cartesian vectors,
and $`e_1=(1,0,0)`.

:::aocm_links
[Paper, p. 103](/../output/pdf/aocm.pdf#page=103) · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData"}[`CartChainBenchmark.Parameters.forestData`] · {bpref "lean:AOCM.RodForest.MechanicalData.domain"}[`RodForest.MechanicalData.domain`] · {bpref "lean:AOCM.RodForest.MechanicalData.ambientMetric"}[`RodForest.MechanicalData.ambientMetric`] · {bpref "lean:AOCM.RodForest.MechanicalData.ambientApplied"}[`RodForest.MechanicalData.ambientApplied`] · {bpref "lean:AOCM.RodForest.MechanicalData.mechanicalModel"}[`RodForest.MechanicalData.mechanicalModel`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData_applied"}[`CartChainBenchmark.Parameters.forestData_applied`]
:::
::::

:::aocm_proof
Apply Definition [12.31](/chapter-12/#paper-12-31) to the mechanical data
of Definition [12.55](/chapter-12/#paper-12-55). Substitution of $`U((t,x))=V(x)`
and the supplied drive gives the displayed force.
:::

## Motion and reactions
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "12.57" "Motion correspondence (cart–pendulum)" "paper-12-57"
Let $`\mathcal M_C` be a cart–pendulum model, with


$$`\mathcal M_C=\mathcal M_{C,\vartheta_\chi}
=(M,h,Q,i,D_{\vartheta_\chi},\widetilde F).`


Put $`g:=i^*h`, and let $`\mathcal M_F:=\mathcal M_{F,\mathcal M_C}` be
its induced Newtonian model. For a nonempty open interval $`I\subseteq\mathbb R`
and $`\gamma\in\operatorname{Adm}_{D_{\vartheta_\chi}}(I)`, put


$$`\sigma_\gamma:I\to T^*Q,\qquad
\sigma_\gamma(t):=
\bigl(\gamma(t),g_{\gamma(t)}^\flat(\dot\gamma(t))\bigr).`


Then


$$`\begin{aligned}
\gamma\in\operatorname{Mot}_{\mathcal M_C}(I)
&\quad\Longleftrightarrow\quad
\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)\\
&\quad\Longleftrightarrow\quad
\ell_\gamma\in\operatorname{Mot}_{\mathscr E_{\mathcal M_C}}(I)\\
&\quad\Longleftrightarrow\quad
\sigma_\gamma\in\operatorname{Mot}^{\mathrm{fH}}_{\vartheta_\chi}(I).
\end{aligned}`



:::aocm_links
[Paper, p. 103](/../output/pdf/aocm.pdf#page=103) · {bpref "lean:AOCM.HolonomicNewtonianModel.ideal_iff_intrinsic"}[`HolonomicNewtonianModel.ideal_iff_intrinsic`] · {bpref "lean:AOCM.RodForest.MechanicalData.ideal_iff_evolution"}[`RodForest.MechanicalData.ideal_iff_evolution`] · {bpref "lean:AOCM.RodForest.MechanicalData.ideal_iff_forcedHamiltonian"}[`RodForest.MechanicalData.ideal_iff_forcedHamiltonian`] · {bpref "lean:AOCM.MassMetric.naturalBranchOn_phaseLift"}[`MassMetric.naturalBranchOn_phaseLift`]
:::
::::

:::aocm_proof
Theorem [11.13](/chapter-11/#paper-11-13) identifies the holonomic and
intrinsic Newtonian motions. Proposition [11.17](/chapter-11/#paper-11-17)
identifies their time–state lifts with evolution motions.
Theorem [12.48](/chapter-12/#paper-12-48), applied to
$`\vartheta_\chi`, gives the forced Hamiltonian criterion through
$`\sigma_\gamma`.
:::

::::aocm_block "Proposition" "12.58" "Cart–pendulum initial-value problem" "paper-12-58"
Let $`\mathcal M_{C,\vartheta_\chi}` be a cart–pendulum model with
inclusion $`i:Q\hookrightarrow(\mathbb R^3)^5`, constraint map
$`c:(\mathbb R^3)^5\to\mathbb R^7`, and collision-free domain $`O`.
Let $`t_0\in\mathbb R` and $`x_0,u_0\in(\mathbb R^3)^5` satisfy


$$`x_0\in O,\qquad c(x_0)=0,\qquad Dc_{x_0}[u_0]=0.`


There is a unique maximal motion
$`\gamma\in\operatorname{Mot}_{\mathcal M_{C,\vartheta_\chi}}(I)`,
where $`I\subseteq\mathbb R` is a nonempty open interval containing $`t_0`, with


$$`(i\circ\gamma)(t_0)=x_0,\qquad
\frac{d}{dt}(i\circ\gamma)(t_0)=u_0.`



:::aocm_links
[Paper, p. 104](/../output/pdf/aocm.pdf#page=104) · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData_equations"}[`CartChainBenchmark.Parameters.forestData_equations`] · {bpref "lean:AOCM.RodForest.MechanicalData.existsUnique_initialState"}[`RodForest.MechanicalData.existsUnique_initialState`] · {bpref "lean:AOCM.RodForest.MechanicalData.unique_maximal_ideal_motion"}[`RodForest.MechanicalData.unique_maximal_ideal_motion`]
:::
::::

:::aocm_proof
Definition [12.55](/chapter-12/#paper-12-55) supplies rod-forest mechanical data
with $`B=\mathbb R\times O`. Apply Theorem [12.33](/chapter-12/#paper-12-33)
and the holonomic motion correspondence.
:::

::::aocm_block "Proposition" "12.59" "Cart–pendulum reaction forces" "paper-12-59"
Let $`\mathcal M_{C,\vartheta_\chi}=(M,h,Q,i,D_{\vartheta_\chi},\widetilde F)`
be a cart–pendulum model, with $`M=(\mathbb R^3)^5`, constraint map
$`c:M\to\mathbb R^7`, and reaction multipliers
$`\lambda:D_{\vartheta_\chi}\to\mathbb R^7`.
For $`z=(t,(q,v_q))\in D_{\vartheta_\chi}`, put


$$`x:=i(q),\qquad \mu:=\lambda(z),\qquad
d_0:=x_2-x_0,\quad d_1:=x_3-x_2,\quad d_2:=x_4-x_3.`


The Euclidean Cartesian representative $`f^{\mathrm{reac}}(z):=(Dc_x)^{\mathsf T}\lambda(z)`
of the reconstructed reaction is


$$`f^{\mathrm{reac}}(z)=
\begin{pmatrix}
\mu_0e_2+\mu_1e_3-\mu_4d_0\\
\mu_2e_2+\mu_3e_3\\
\mu_4d_0-\mu_5d_1\\
\mu_5d_1-\mu_6d_2\\
\mu_6d_2
\end{pmatrix}.`



:::aocm_links
[Paper, p. 104](/../output/pdf/aocm.pdf#page=104) · {bpref "lean:AOCM.RodForest.MechanicalData.reaction_formula"}[`RodForest.MechanicalData.reaction_formula`] · {bpref "lean:AOCM.RodForest.MechanicalData.rail_reaction_work"}[`RodForest.MechanicalData.rail_reaction_work`] · {bpref "lean:AOCM.RodForest.MechanicalData.rod_reaction_work"}[`RodForest.MechanicalData.rod_reaction_work`] · {bpref "lean:AOCM.CartChainBenchmark.forestGeometry_link"}[`CartChainBenchmark.forestGeometry_link`] · {bpref "lean:AOCM.CartChainBenchmark.forestGeometry_equations"}[`CartChainBenchmark.forestGeometry_equations`]
:::
::::

:::aocm_proof
For $`w=(w_0,\ldots,w_4)\in M`,


$$`\begin{aligned}
\langle\lambda(z),Dc_x[w]\rangle
={}&\langle\mu_0e_2+\mu_1e_3,w_0\rangle
+\langle\mu_2e_2+\mu_3e_3,w_1\rangle\\
&+\mu_4\langle d_0,w_2-w_0\rangle
+\mu_5\langle d_1,w_3-w_2\rangle
+\mu_6\langle d_2,w_4-w_3\rangle.
\end{aligned}`


Collect the coefficients of each $`w_i`.
:::

::::aocm_block "Definition" "12.60" "Cart–pendulum rod tension" "paper-12-60"
Let $`\mathcal M_{C,\vartheta_\chi}` be a cart–pendulum model,
with rod lengths $`(\ell_j)_{j=0}^2` and reaction multipliers
$`\lambda:D_{\vartheta_\chi}\to\mathbb R^7`.
The _tension in rod $`j`_ is


$$`T_j:D_{\vartheta_\chi}\to\mathbb R,\qquad
T_j(z):=-\lambda_{4+j}(z)\ell_j\qquad(j=0,1,2).`



:::aocm_links
[Paper, p. 104](/../output/pdf/aocm.pdf#page=104) · {bpref "lean:AOCM.RodForest.MechanicalData.tension"}[`RodForest.MechanicalData.tension`] · {bpref "lean:AOCM.RodForest.MechanicalData.rodForce_eq_tension"}[`RodForest.MechanicalData.rodForce_eq_tension`]
:::
::::

:::aocm_block "Remark" "" "" ""
The scalar $`T_j>0` denotes tension and $`T_j<0` compression.
Both are allowed for the rigid rods; there is no slack–taut switch.
:::

:::aocm_block "Remark" "" "" ""
Rail forces are external to the particle system. Their zero power on
admitted velocities does not imply a zero resultant, so opposite rod-force pairs alone do not imply
conservation of total momentum.
:::

## Energy
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "12.61" "Cart–pendulum energy balance" "paper-12-61"
Let $`\mathcal M_{C,\vartheta_\chi}` be the holonomic Newtonian model
of a cart–pendulum parameter tuple $`\chi`, with driving amplitude
$`A`, frequency $`\omega`, drag coefficients
$`\eta=(\eta_i)_{i=0}^4`, inclusion $`i:Q\hookrightarrow(\mathbb R^3)^5`,
and mechanical energy $`E:D_{\vartheta_\chi}\to\mathbb R`.
For every nonempty open interval $`I\subseteq\mathbb R` and every
$`\gamma\in\operatorname{Mot}_{\mathcal M_{C,\vartheta_\chi}}(I)`, put
$`\beta=i\circ\gamma=(\beta_0,\ldots,\beta_4)`. Then


$$`\frac{d}{dt}(E\circ\ell_\gamma)(t)
 =A\cos(\omega t)\langle e_1,\dot\beta_0(t)\rangle
     -\sum_{i=0}^4\eta_i\|\dot\beta_i(t)\|^2
     \qquad(t\in I).`



:::aocm_links
[Paper, p. 105](/../output/pdf/aocm.pdf#page=105) · {bpref "lean:AOCM.RodForest.MechanicalData.energy_formula"}[`RodForest.MechanicalData.energy_formula`] · {bpref "lean:AOCM.RodForest.MechanicalData.energy_balance_on_motion"}[`RodForest.MechanicalData.energy_balance_on_motion`] · {bpref "lean:AOCM.Cartesian.potentialOfConfiguration_timeDerivative"}[`Cartesian.potentialOfConfiguration_timeDerivative`] · {bpref "lean:AOCM.Particles.harmonicDrive_power"}[`Particles.harmonicDrive_power`] · {bpref "lean:AOCM.RodForest.MechanicalData.reaction_power_zero"}[`RodForest.MechanicalData.reaction_power_zero`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData_energy_balance"}[`CartChainBenchmark.Parameters.forestData_energy_balance`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData_energy"}[`CartChainBenchmark.Parameters.forestData_energy`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData_potential_timeDerivative"}[`CartChainBenchmark.Parameters.forestData_potential_timeDerivative`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData_drive_power"}[`CartChainBenchmark.Parameters.forestData_drive_power`]
:::
::::

:::aocm_proof
In Proposition [12.40](/chapter-12/#paper-12-40), $`\partial_tU=0`, and
the driving covector evaluated on velocity is
$`A\cos(\omega t)\langle e_1,\dot\beta_0(t)\rangle`.
:::

::::aocm_block "Proposition" "12.62" "Cart–pendulum dissipation" "paper-12-62"
Let $`\mathcal M_{C,\vartheta_\chi}` be the holonomic Newtonian model
of a cart–pendulum parameter tuple $`\chi` with driving amplitude
$`A=0`, inclusion $`i:Q\hookrightarrow(\mathbb R^3)^5`, and drag
coefficients $`\eta=(\eta_i)_{i=0}^4`. Let
$`E:D_{\vartheta_\chi}\to\mathbb R` be its mechanical energy.
For every nonempty open interval $`I\subseteq\mathbb R` and every
$`\gamma\in\operatorname{Mot}_{\mathcal M_{C,\vartheta_\chi}}(I)`,


$$`\frac{d}{dt}(E\circ\ell_\gamma)(t)\leq0\qquad(t\in I).`



:::aocm_links
[Paper, p. 105](/../output/pdf/aocm.pdf#page=105) · {bpref "lean:AOCM.RodForest.MechanicalData.energy_rate_nonpos"}[`RodForest.MechanicalData.energy_rate_nonpos`] · {bpref "lean:AOCM.RodForest.MechanicalData.energy_balance_on_motion"}[`RodForest.MechanicalData.energy_balance_on_motion`] · {bpref "lean:AOCM.Cartesian.potentialOfConfiguration_timeDerivative"}[`Cartesian.potentialOfConfiguration_timeDerivative`] · {bpref "lean:AOCM.Particles.harmonicDrive_power"}[`Particles.harmonicDrive_power`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData_energy_rate_nonpos"}[`CartChainBenchmark.Parameters.forestData_energy_rate_nonpos`]
:::
::::

:::aocm_proof
Put $`\beta=i\circ\gamma`. The drive term vanishes, and each
$`\eta_i\|\dot\beta_i(t)\|^2` is nonnegative.
:::

::::aocm_block "Proposition" "12.63" "Cart–pendulum energy conservation" "paper-12-63"
Let $`\mathcal M_{C,\vartheta_\chi}` be the holonomic Newtonian model
of a cart–pendulum parameter tuple $`\chi` with driving amplitude
$`A=0` and drag coefficients $`\eta=(0,0,0,0,0)`. Let $`E:D_{\vartheta_\chi}\to\mathbb R` be its mechanical energy.
For every nonempty open interval $`I\subseteq\mathbb R` and every
$`\gamma\in\operatorname{Mot}_{\mathcal M_{C,\vartheta_\chi}}(I)`,
$`E\circ\ell_\gamma` is constant on $`I`.

:::aocm_links
[Paper, p. 105](/../output/pdf/aocm.pdf#page=105) · {bpref "lean:AOCM.RodForest.MechanicalData.energy_conserved"}[`RodForest.MechanicalData.energy_conserved`] · {bpref "lean:AOCM.Cartesian.potentialOfConfiguration_timeDerivative"}[`Cartesian.potentialOfConfiguration_timeDerivative`] · {bpref "lean:AOCM.Particles.harmonicDrive_power"}[`Particles.harmonicDrive_power`] · {bpref "lean:AOCM.SecondOrderField.firstIntegral_iff_constant_on_motions"}[`SecondOrderField.firstIntegral_iff_constant_on_motions`] · {bpref "lean:AOCM.HolonomicNewtonianModel.ideal_iff_intrinsic"}[`HolonomicNewtonianModel.ideal_iff_intrinsic`] · {bpref "lean:AOCM.CartChainBenchmark.Parameters.forestData_energy_constant"}[`CartChainBenchmark.Parameters.forestData_energy_constant`]
:::
::::

:::aocm_proof
The energy balance has zero right-hand side. A differentiable function
with zero derivative is constant on the interval $`I`.
:::

:::aocm_block "Remark" "" "" ""
These results hold on the collision-free domain. In particular, the
initial-value result guarantees maximal motion within that domain;
it does not continue a motion through a particle collision.
:::

import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "9. Lagrangian Mechanics and Correspondences" =>
%%%
tag := "chapter-9"
file := "chapter-9"
htmlSplit := .never
number := false
%%%

# Lagrangians and regularity
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "9.1" "Lagrangian" "paper-9-1"
Let $`Q` be a configuration manifold and $`D\subseteq\mathcal E_Q` an evolution domain.
A _smooth Lagrangian on $`D`_ is a function
$`L\in C^\infty(D,\mathbb R)`.

:::aocm_links
[Paper, p. 53](/../output/pdf/aocm.pdf#page=53) · {bpref "lean:AOCM.Lagrangian"}[`Lagrangian`]
:::
::::

:::aocm_block "Remark" "" "" ""
Supplying $`L` is additional data. It neither follows from calling a
field second-order nor requires $`L` to equal kinetic minus potential
energy ([Marsden and Ratiu 1999](/references/#cite-marsden1999introduction), Sections 7.1–7.4).
:::

::::aocm_block "Definition" "9.2" "Canonical momentum" "paper-9-2"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q` an evolution domain, and $`L\in C^\infty(D,\mathbb R)`.
Its _canonical momentum_ at $`z=(t,(q,v_q))\in D` is
$`p_{L}(z)\in T_q^*Q`, defined by


$$`p_{L}(z)[w_q]:=
\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
 L\bigl((t,(q,v_q+\varepsilon w_q))\bigr)
 \qquad(w_q\in T_qQ).`



:::aocm_links
[Paper, p. 53](/../output/pdf/aocm.pdf#page=53) · {bpref "lean:AOCM.Lagrangian.momentum"}[`Lagrangian.momentum`]
:::
::::

::::aocm_block "Definition" "9.3" "Velocity Hessian" "paper-9-3"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q` an evolution domain, and $`L\in C^\infty(D,\mathbb R)`.
Its _velocity Hessian_ at $`z=(t,(q,v_q))\in D` is the symmetric
bilinear form $`W_{L}(z):T_qQ\times T_qQ\to\mathbb R` given by


$$`W_{L}(z)(w_q,r_q):=
\left.\frac{\partial^2}{\partial\varepsilon\,\partial\delta}
\right|_{(\varepsilon,\delta)=(0,0)}
L\bigl((t,(q,v_q+\varepsilon w_q+\delta r_q))\bigr)
\qquad(w_q,r_q\in T_qQ).`



:::aocm_links
[Paper, p. 53](/../output/pdf/aocm.pdf#page=53) · {bpref "lean:AOCM.Lagrangian.velocityHessian"}[`Lagrangian.velocityHessian`] · {bpref "lean:AOCM.Lagrangian.velocityHessian_symmetric"}[`Lagrangian.velocityHessian_symmetric`]
:::
::::

::::aocm_block "Definition" "9.4" "Regular Lagrangian" "paper-9-4"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`L\in C^\infty(D,\mathbb R)`.
The Lagrangian $`L` is _regular_ if and only if


$$`\forall z=(t,(q,v_q))\in D,\qquad
\bigl[w_q\mapsto W_L(z)(w_q,\cdot)\bigr]:T_qQ\to T_q^*Q
\quad\text{is an isomorphism}.`



:::aocm_links
[Paper, p. 53](/../output/pdf/aocm.pdf#page=53) · {bpref "lean:AOCM.Lagrangian.IsRegular"}[`Lagrangian.IsRegular`]
:::
::::

::::aocm_block "Definition" "9.5" "Singular Lagrangian" "paper-9-5"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`L\in C^\infty(D,\mathbb R)`.
The Lagrangian $`L` is _singular_ if and only if it is not regular.

:::aocm_links
[Paper, p. 53](/../output/pdf/aocm.pdf#page=53) · {bpref "lean:AOCM.Lagrangian.IsSingular"}[`Lagrangian.IsSingular`]
:::
::::

:::aocm_block "Remark" "" "" ""
Regularity asks whether the Euler–Lagrange equations determine
acceleration, not whether a kinetic energy is positive. A regular
velocity Hessian may be indefinite.
:::

:::aocm_block "Remark" "" "" ""
A singular Lagrangian may impose constraints rather than prescribe a
second-order field on every state. Singularity alone supplies neither
a constraint algorithm nor a claim of physically nonunique motion.
:::

# Action and stationary histories
%%%
number := false
htmlSplit := .never
%%%

:::aocm_block "Notation" "" "Curves on closed intervals" "not-closed-interval-curves"
For a smooth manifold $`M` and $`a<b`, $`C^2([a,b],M)`
denotes the restrictions of $`C^2` curves on open intervals containing
$`[a,b]`. Endpoint derivatives are those of an extension; their
values are independent of the extension.
:::

::::aocm_block "Definition" "9.6" "Action functional" "paper-9-6"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, $`L\in C^\infty(D,\mathbb R)`, and $`a,b\in\mathbb R`, $`a<b`.
The _action functional of $`L` on $`[a,b]`_ is


$$`\mathcal A_{L,[a,b]}:
\left\{\gamma\in C^2([a,b],Q):
\begin{array}{l}
\forall t\in[a,b],\\
(t,(\gamma(t),\dot\gamma(t)))\in D
\end{array}\right\}\longrightarrow\mathbb R,`




$$`\mathcal A_{L,[a,b]}[\gamma]
:=\int_a^b L\bigl((t,(\gamma(t),\dot\gamma(t)))\bigr)\,dt.`



:::aocm_links
[Paper, p. 54](/../output/pdf/aocm.pdf#page=54) · {bpref "lean:AOCM.Lagrangian.action"}[`Lagrangian.action`]
:::
::::

::::aocm_block "Definition" "9.7" "Admissible fixed-endpoint variation" "paper-9-7"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, $`\gamma\in\operatorname{Adm}_D(I)`,
$`[a,b]\subset I`, $`a<b`, and $`\varepsilon_0>0`.
A map $`V:(-\varepsilon_0,\varepsilon_0)\times[a,b]\to Q`,
with a $`C^2` extension to an open neighborhood of its domain,
is an _admissible fixed-endpoint variation of $`\gamma`
on $`[a,b]`_ if and only if


$$`\begin{aligned}
&\forall t\in[a,b],&&V((0,t))=\gamma(t),\\
&\forall |\varepsilon|<\varepsilon_0,&&
V((\varepsilon,a))=\gamma(a),\quad V((\varepsilon,b))=\gamma(b),\\
&\forall |\varepsilon|<\varepsilon_0\ \forall t\in[a,b],&&
\bigl(t,(V((\varepsilon,t)),\partial_tV((\varepsilon,t)))\bigr)\in D.
\end{aligned}`


Here $`\partial_tV((\varepsilon,t))` denotes the velocity of
$`t\mapsto V((\varepsilon,t))`.

:::aocm_links
[Paper, p. 54](/../output/pdf/aocm.pdf#page=54) · {bpref "lean:AOCM.Lagrangian.Variation"}[`Lagrangian.Variation`]
:::
::::

::::aocm_block "Definition" "9.8" "Stationary-action history" "paper-9-8"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, $`L\in C^\infty(D,\mathbb R)`, and
$`\gamma\in\operatorname{Adm}_D(I)`.
The history $`\gamma` is a _stationary-action history for $`L`_,
or is _stationary for $`L`_, if and only if


$$`\left.\frac{d}{d\varepsilon}\right|_{0}
\mathcal A_{L,[a,b]}[t\mapsto V((\varepsilon,t))]=0`


for every $`[a,b]\subset I`, $`a<b`, and every admissible
fixed-endpoint variation $`V` of $`\gamma` on $`[a,b]`.

:::aocm_links
[Paper, p. 54](/../output/pdf/aocm.pdf#page=54) · {bpref "lean:AOCM.Lagrangian.IsStationary"}[`Lagrangian.IsStationary`]
:::
::::

# Lagrangian formulation
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "9.9" "Lagrangian principle: Hamilton's principle (fixed endpoints)" "paper-9-9"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, $`L\in C^\infty(D,\mathbb R)`,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\gamma\in\operatorname{Adm}_D(I)`.
The history $`\gamma` satisfies the _Lagrangian principle for $`L`_
if and only if it is stationary for $`L`.

:::aocm_links
[Paper, p. 54](/../output/pdf/aocm.pdf#page=54) · {bpref "lean:AOCM.LagrangianPrinciple"}[`LagrangianPrinciple`]
:::
::::

::::aocm_block "Definition" "9.10" "Lagrangian model" "paper-9-10"
A _Lagrangian model_ is a tuple $`\mathcal M_L=(Q,D,L)`
with


$$`\begin{aligned}
&Q\text{ a configuration manifold},\\
&D\subseteq\mathcal E_Q\text{ an evolution domain},\\
&L\in C^\infty(D,\mathbb R).
\end{aligned}`


Its principle is the Lagrangian principle.

:::aocm_links
[Paper, p. 55](/../output/pdf/aocm.pdf#page=55) · {bpref "lean:AOCM.LagrangianModel"}[`LagrangianModel`] · {bpref "lean:AOCM.LagrangianModel.IsMotion"}[`LagrangianModel.IsMotion`]
:::
::::

:::aocm_block "Remark" "" "" ""
The stationary-action law is a condition on histories and variations,
imposed before an evolution field is constructed. Neither its
formulation nor the Euler–Lagrange criterion requires an invertible
velocity Hessian. That hypothesis enters the evolution-field
construction.
:::

::::aocm_block "Definition" "9.11" "Lagrangian motion" "paper-9-11"
Let $`\mathcal M_L=(Q,D,L)` be a Lagrangian model and
$`I\subseteq\mathbb R` a nonempty open interval.
The _Lagrangian motions of $`\mathcal M_L` on $`I`_ form


$$`\operatorname{Mot}_{\mathcal M_L}(I):=
\{\gamma\in\operatorname{Adm}_D(I):
\gamma\text{ is stationary for }L\}.`



:::aocm_links
[Paper, p. 55](/../output/pdf/aocm.pdf#page=55) · {bpref "lean:AOCM.LagrangianModel.IsMotion"}[`LagrangianModel.IsMotion`] · {bpref "lean:AOCM.LagrangianModel.Motion"}[`LagrangianModel.Motion`]
:::
::::

:::aocm_block "Notation" "" "Lagrangian realization" "not-lagrangian-realization"
Let $`\mathcal M_L=(Q,D,L)` be a Lagrangian model and
$`\mathscr E=(TQ,D,\Gamma)` an evolution model.
For every nonempty open interval $`I\subseteq\mathbb R`, put


$$`\ell_I:\operatorname{Mot}_{\mathcal M_L}(I)\to C^1(I,D),
\qquad\ell_I(\gamma):=\ell_\gamma.`


Write


$$`\mathscr E\mathrel{⤇} \mathcal M_L
\quad\Longleftrightarrow\quad
\mathscr E\mathrel{⤇}_{\ell}(\operatorname{Mot}_{\mathcal M_L}(I))_I,
\qquad\ell:=(\ell_I)_I.`


:::

::::aocm_block "Theorem" "9.12" "Hamilton's principle: Euler–Lagrange criterion" "paper-9-12"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q` an evolution domain, $`L\in C^\infty(D,\mathbb R)`, and
$`\gamma\in\operatorname{Adm}_D(I)`.
Then $`\gamma` is stationary for $`L` if and only if the following holds:
for every chart $`\varphi:\mathcal U\to\mathcal V` and every nonempty open interval
$`J\subseteq I` with $`\gamma(J)\subseteq\mathcal U`, the coordinate history
$`\xi:=\varphi\circ(\gamma|_J)` satisfies, with
$`L_\varphi:=L\circ\widehat\varphi^{-1}`,


$$`\frac{d}{dt}\left[
 \frac{\partial L_\varphi}{\partial u^i}
 \bigl((t,(\xi(t),\dot\xi(t)))\bigr)\right]
=
\frac{\partial L_\varphi}{\partial x^i}
 \bigl((t,(\xi(t),\dot\xi(t)))\bigr),
\qquad t\in J,\quad i=1,\ldots,\dim Q.`



:::aocm_links
[Paper, p. 55](/../output/pdf/aocm.pdf#page=55) · {bpref "lean:AOCM.Lagrangian.stationary_iff_eulerLagrange"}[`Lagrangian.stationary_iff_eulerLagrange`] · {bpref "lean:AOCM.Lagrangian.Variation.stateMap_contMDiffOn"}[`Lagrangian.Variation.stateMap_contMDiffOn`] · {bpref "lean:AOCM.Lagrangian.Variation.integrand_contDiffAt"}[`Lagrangian.Variation.integrand_contDiffAt`] · {bpref "lean:AOCM.Lagrangian.Variation.action_hasDerivAt"}[`Lagrangian.Variation.action_hasDerivAt`] · {bpref "lean:AOCM.Lagrangian.Variation.action_deriv_inChart"}[`Lagrangian.Variation.action_deriv_inChart`] · {bpref "lean:AOCM.Lagrangian.Variation.parameterVector_endpoint"}[`Lagrangian.Variation.parameterVector_endpoint`] · {bpref "lean:AOCM.Lagrangian.isStationary_iff_integral_firstVariation"}[`Lagrangian.isStationary_iff_integral_firstVariation`] · {bpref "lean:AOCM.Lagrangian.stationary_of_eulerLagrange"}[`Lagrangian.stationary_of_eulerLagrange`] · {bpref "lean:AOCM.Lagrangian.Variation.initial_stateMap"}[`Lagrangian.Variation.initial_stateMap`] · {bpref "lean:AOCM.Lagrangian.Variation.initial_momentum_rate"}[`Lagrangian.Variation.initial_momentum_rate`] · {bpref "lean:AOCM.Lagrangian.Variation.firstVariation_eq_pairing_rate"}[`Lagrangian.Variation.firstVariation_eq_pairing_rate`] · {bpref "lean:AOCM.Lagrangian.Variation.action_deriv_eq_zero_of_eulerLagrange"}[`Lagrangian.Variation.action_deriv_eq_zero_of_eulerLagrange`] · {bpref "lean:AOCM.Lagrangian.Variation.exists_coordinatePerturbation"}[`Lagrangian.Variation.exists_coordinatePerturbation`] · {bpref "lean:AOCM.Lagrangian.Variation.exists_prescribed_coordinate_variation"}[`Lagrangian.Variation.exists_prescribed_coordinate_variation`] · {bpref "lean:AOCM.Lagrangian.integral_coordinate_variation_eq_zero"}[`Lagrangian.integral_coordinate_variation_eq_zero`] · {bpref "lean:AOCM.Lagrangian.eulerLagrange_of_stationary"}[`Lagrangian.eulerLagrange_of_stationary`] · {bpref "lean:AOCM.Lagrangian.integral_component_variation_eq_zero"}[`Lagrangian.integral_component_variation_eq_zero`] · {bpref "lean:AOCM.Lagrangian.partialV_scalarDeriv_eq_deriv_history"}[`Lagrangian.partialV_scalarDeriv_eq_deriv_history`] · {bpref "lean:AOCM.eq_zero_of_integral_polynomial_tests"}[`eq_zero_of_integral_polynomial_tests`] · {bpref "lean:AOCM.deriv_eq_of_integral_variations"}[`deriv_eq_of_integral_variations`]
:::
::::

:::aocm_proof
Fix a chart $`\varphi:\mathcal U\to\mathcal V` and an interval
$`J\subseteq I` with $`\gamma(J)\subseteq\mathcal U`.
Put $`\xi:=\varphi\circ(\gamma|_J)`. Choose $`[a,b]\subset J`,
$`a<b`, and an admissible fixed-endpoint variation $`V` of $`\gamma`
on $`[a,b]`. After shrinking its parameter interval, its image lies
in $`\mathcal U`, by compactness of $`[a,b]`. Put
$`h(t):=\partial_\varepsilon(\varphi\circ V)((0,t))`.
The first variation of the action is


$$`\delta\mathcal A
 =\left[\sum_i L_{\varphi,u^i}h^i\right]_a^b
 +\int_a^b\sum_i
 \left(L_{\varphi,x^i}-\frac{d}{dt}L_{\varphi,u^i}\right)h^i\,dt,`


by differentiation and integration by parts; here all derivatives of
$`L_\varphi` are evaluated along
$`(t,(\xi(t),\dot\xi(t)))`.
Compactly supported coordinate variations are admissible for small
$`\varepsilon`, since $`D` is open. If a continuous coefficient
in the integral were nonzero, a compactly supported variation of matching
sign would give a nonzero first variation. This proves necessity.
For sufficiency, take any $`[a,b]\subset I` and any admissible
fixed-endpoint variation on $`[a,b]`. Subdivide $`[a,b]` into chart
segments and apply the same integration-by-parts formula on each;
the restricted variations need not fix the interior subdivision points.
Interior boundary terms cancel because
they are the intrinsic pairing of $`p_{L}` with the variation vector;
the endpoint terms vanish. Thus every allowed variation has zero
first variation.
:::

:::aocm_block "Remark" "" "" ""
The endpoint condition belongs to the variations used to test a given
history. It does not assert existence or uniqueness for a prescribed
pair of endpoints, and it does not replace initial position and velocity
([Tong ](/references/#cite-tongdynamics), Sections 2.1–2.2).
:::

:::aocm_block "Remark" "" "" ""
Stationary action need not be a minimum
([Tong ](/references/#cite-tongdynamics), Sections 2.1–2.2).
:::

# Dynamics and Newtonian correspondence
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "9.13" "Regular Lagrangian evolution field" "paper-9-13"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q` an evolution domain and $`L\in C^\infty(D,\mathbb R)` regular. There is a unique smooth
$`\Gamma_{L}\in\operatorname{SODE}^1(D)` whose acceleration components,
in every induced state chart $`\widehat\varphi`, with
$`L_\varphi:=L\circ\widehat\varphi^{-1}`, satisfy


$$`\sum_j L_{\varphi,u^i u^j}\,a_\varphi^j
 =L_{\varphi,x^i}-L_{\varphi,t u^i}
   -\sum_j L_{\varphi,x^j u^i}\,u^j,
\qquad i=1,\ldots,\dim Q,`


at every $`(t,(x,u))` in the coordinate domain, with all derivatives
of $`L_\varphi` evaluated at that state.

:::aocm_links
[Paper, p. 56](/../output/pdf/aocm.pdf#page=56) · {bpref "lean:AOCM.Lagrangian.dynamics_stationary"}[`Lagrangian.dynamics_stationary`] · {bpref "lean:AOCM.Lagrangian.dynamics_coordinate"}[`Lagrangian.dynamics_coordinate`] · {bpref "lean:AOCM.Lagrangian.regularAcceleration_contDiffAt"}[`Lagrangian.regularAcceleration_contDiffAt`] · {bpref "lean:AOCM.Lagrangian.coordinateEulerLagrange_iff_regularAcceleration"}[`Lagrangian.coordinateEulerLagrange_iff_regularAcceleration`] · {bpref "lean:AOCM.Lagrangian.eulerLagrangeResidual_transition"}[`Lagrangian.eulerLagrangeResidual_transition`] · {bpref "lean:AOCM.Lagrangian.regularFieldInChart_eq"}[`Lagrangian.regularFieldInChart_eq`] · {bpref "lean:AOCM.Lagrangian.regularField_contMDiff"}[`Lagrangian.regularField_contMDiff`] · {bpref "lean:AOCM.Lagrangian.regularLaw_motion_iff_stationary"}[`Lagrangian.regularLaw_motion_iff_stationary`] · {bpref "lean:AOCM.Lagrangian.dynamics_eq_regularLaw"}[`Lagrangian.dynamics_eq_regularLaw`] · {bpref "lean:AOCM.Lagrangian.existsUnique_coordinate_dynamics"}[`Lagrangian.existsUnique_coordinate_dynamics`] · {bpref "lean:AOCM.Lagrangian.eq_dynamics_of_coordinate"}[`Lagrangian.eq_dynamics_of_coordinate`]
:::
::::

:::aocm_proof
The velocity-Hessian matrix is invertible, so the displayed linear
system defines smooth acceleration functions. Expanding the total
derivative in Theorem [9.12](/chapter-9/#paper-9-12) gives exactly this
system. On an overlap of configuration charts $`\varphi,\psi`, put
$`f:=\psi\circ\varphi^{-1}`, restricted to that overlap.
For an admissible history $`\gamma:J\to Q` whose image lies there,
put $`\xi:=\varphi\circ\gamma`, and let $`E_\varphi` be the column with
components


$$`(E_\varphi)_i(t):=
\frac{d}{dt}L_{\varphi,u^i}\bigl((t,(\xi(t),\dot\xi(t)))\bigr)
-L_{\varphi,x^i}\bigl((t,(\xi(t),\dot\xi(t)))\bigr).`


Define $`E_\psi` in the other chart. The chain rule gives


$$`E_\varphi(t)=(Df_{\xi(t)})^{\mathsf T}E_\psi(t).`


Indeed, differentiating the momentum transformation introduces
derivatives of $`Df`; they cancel the corresponding terms in the
position derivative of $`L_\varphi`.
A local solution of
$`\ddot\xi(t)=a_\varphi((t,(\xi(t),\dot\xi(t))))`
exists through every state in the overlap and satisfies $`E_\varphi=0`.
Hence $`E_\psi=0`, and uniqueness of the acceleration in the other
chart gives, at every such state,


$$`a_\psi\bigl((t,(f(x),Df_xu))\bigr)
=Df_xa_\varphi\bigl((t,(x,u))\bigr)+D^2f_x[u,u].`


Proposition [A.2](/chapter-a/#paper-A-2) therefore glues these local fields
into a smooth second-order field. Any other field satisfying the
stated equations has the same uniquely determined acceleration
components in every induced chart, and hence equals $`\Gamma_{L}`.
:::

::::aocm_block "Theorem" "9.14" "Lagrangian realization (regular)" "paper-9-14"
Let $`\mathcal M_L=(Q,D,L)` be a Lagrangian model with $`L` regular.
The field $`\Gamma_L` is the unique evolution field
$`\Gamma` on $`D` satisfying


$$`\mathscr E=(TQ,D,\Gamma)\text{ is an evolution model},
\qquad\mathscr E\mathrel{⤇}\mathcal M_L.`



:::aocm_links
[Paper, p. 57](/../output/pdf/aocm.pdf#page=57) · {bpref "lean:AOCM.LagrangianModel.toEvolutionModel_motion_iff"}[`LagrangianModel.toEvolutionModel_motion_iff`] · {bpref "lean:AOCM.LagrangianModel.realizes"}[`LagrangianModel.realizes`] · {bpref "lean:AOCM.LagrangianModel.realizesModel"}[`LagrangianModel.realizesModel`] · {bpref "lean:AOCM.LagrangianModel.realization_unique"}[`LagrangianModel.realization_unique`] · {bpref "lean:AOCM.LagrangianModel.existsUnique_realization"}[`LagrangianModel.existsUnique_realization`]
:::
::::

:::aocm_proof
Proposition [9.13](/chapter-9/#paper-9-13) supplies the smooth second-order
field $`\Gamma_{L}`. Theorem [2.10](/chapter-2/#paper-2-10) gives local
existence and uniqueness, so $`\mathscr E=(TQ,D,\Gamma_{L})`
is an evolution model.
For $`\gamma\in\operatorname{Adm}_D(I)`, the Euler–Lagrange equations
on each chart segment are


$$`\sum_j L_{\varphi,u^iu^j}\ddot\xi^j
=L_{\varphi,x^i}-L_{\varphi,tu^i}
 -\sum_j L_{\varphi,x^ju^i}\dot\xi^j,`


with derivatives evaluated at $`(t,(\xi(t),\dot\xi(t)))`.
Regularity and Proposition [9.13](/chapter-9/#paper-9-13) make this
precisely the configuration-motion equation of $`\Gamma_{L}`.
Theorem [9.12](/chapter-9/#paper-9-12) and
Proposition [2.15](/chapter-2/#paper-2-15) therefore give
$`\ell_I(\operatorname{Mot}_{\mathcal M_L}(I))=
\operatorname{Mot}_{\mathscr E}(I)`.
Uniqueness follows from Proposition [2.21](/chapter-2/#paper-2-21).
:::

::::aocm_block "Definition" "9.15" "Associated evolution model (regular Lagrangian)" "paper-9-15"
Let $`\mathcal M_L=(Q,D,L)` be a Lagrangian model with $`L` regular.
Its _associated evolution model_ is the unique realization from
Theorem [9.14](/chapter-9/#paper-9-14):


$$`\mathscr E_{\mathcal M_L}:=(TQ,D,\Gamma_{L}).`



:::aocm_links
[Paper, p. 57](/../output/pdf/aocm.pdf#page=57) · {bpref "lean:AOCM.LagrangianModel.toEvolutionModel"}[`LagrangianModel.toEvolutionModel`] · {bpref "lean:AOCM.LagrangianModel.toEvolutionModel_isSecondOrder"}[`LagrangianModel.toEvolutionModel_isSecondOrder`] · {bpref "lean:AOCM.LagrangianModel.toEvolutionModel_field"}[`LagrangianModel.toEvolutionModel_field`]
:::
::::

::::aocm_block "Proposition" "9.16" "Lagrangian–evolution motion correspondence" "paper-9-16"
Let $`\mathcal M_L=(Q,D,L)` be a Lagrangian model with $`L` regular.
For every nonempty open interval $`I\subseteq\mathbb R`,


$$`\operatorname{Mot}_{\mathcal M_L}(I)
\xrightarrow{\ \sim\ }\operatorname{Mot}_{\mathscr E_{\mathcal M_L}}(I),
\qquad \gamma\longmapsto\ell_\gamma,`


with inverse $`\eta\mapsto\pi_D\circ\eta`.

:::aocm_links
[Paper, p. 57](/../output/pdf/aocm.pdf#page=57) · {bpref "lean:AOCM.LagrangianModel.motionEquiv_bijective"}[`LagrangianModel.motionEquiv_bijective`] · {bpref "lean:AOCM.LagrangianModel.motionEquiv_curve"}[`LagrangianModel.motionEquiv_curve`]
:::
::::

:::aocm_proof
Theorem [9.14](/chapter-9/#paper-9-14) and
Proposition [2.18](/chapter-2/#paper-2-18) give the bijection.
Projection recovers the original history, giving the stated inverse.
:::

::::aocm_block "Proposition" "9.17" "Maximality under Lagrangian realization" "paper-9-17"
Let $`\mathcal M_L=(Q,D,L)` be a Lagrangian model with $`L` regular,
$`I\subseteq\mathbb R` a nonempty open interval, and
$`\gamma\in\operatorname{Mot}_{\mathcal M_L}(I)`.
The lift $`\ell_\gamma` is maximal for $`\mathscr E_{\mathcal M_L}`
if and only if


$$`\begin{gathered}
\forall J\supseteq I\text{ nonempty open interval},\quad
\forall\widetilde\gamma\in\operatorname{Mot}_{\mathcal M_L}(J),\\
\widetilde\gamma|_I=\gamma\quad\Longrightarrow\quad J=I.
\end{gathered}`



:::aocm_links
[Paper, p. 57](/../output/pdf/aocm.pdf#page=57) · {bpref "lean:AOCM.LagrangianModel.motionEquiv_isMaximal_iff"}[`LagrangianModel.motionEquiv_isMaximal_iff`] · {bpref "lean:AOCM.LagrangianModel.motionEquiv_extends_iff"}[`LagrangianModel.motionEquiv_extends_iff`] · {bpref "lean:AOCM.LagrangianModel.motionEquiv_restrict"}[`LagrangianModel.motionEquiv_restrict`]
:::
::::

:::aocm_proof
The lift and inverse of Proposition [9.16](/chapter-9/#paper-9-16)
commute with restriction. They therefore send proper extensions to
proper extensions in both directions.
:::

::::aocm_block "Example" "" "Singular Lagrangian: obstruction to full-domain realization" "paper-9-ex1"
Let $`Q=\mathbb R^2`, write $`x=(x^1,x^2)`, and set
$`L((t,(x,u)))=x^1x^2` on $`\mathbb R\times T\mathbb R^2`.
The velocity Hessian vanishes. For a history $`\gamma\in C^2(I,Q)`,
let $`\xi:I\to\mathbb R^2` be its Cartesian coordinate history.
The Euler–Lagrange equations are $`\xi^2(t)=0` and $`\xi^1(t)=0`;
hence the only stationary configuration
history on any interval is $`\gamma(t)=(0,0)`.
No stationary history passes through a nonzero position or velocity.
Thus singularity can remove admissible initial states rather than give
several motions through each state. The Lagrangian model $`(Q,\mathbb R\times T\mathbb R^2,L)` admits no
evolution realization on the full domain
$`\mathbb R\times T\mathbb R^2`: an alleged realization would have a local
evolution motion through a nonzero position. Reconstruction
would give a stationary history through that position, a contradiction.
This conclusion fixes the original state space and domain; it does not
exclude a description on a reduced constraint space.

:::aocm_links
[Paper, p. 58](/../output/pdf/aocm.pdf#page=58) · {bpref "lean:AOCM.VariationalExamples.singular_unique_history"}[`VariationalExamples.singular_unique_history`] · {bpref "lean:AOCM.VariationalExamples.singularLagrangian_hessian"}[`VariationalExamples.singularLagrangian_hessian`] · {bpref "lean:AOCM.VariationalExamples.singularLagrangian_stationary"}[`VariationalExamples.singularLagrangian_stationary`] · {bpref "lean:AOCM.Lagrangian.stationary_iff_eulerLagrange_chart"}[`Lagrangian.stationary_iff_eulerLagrange_chart`] · {bpref "lean:AOCM.VariationalExamples.singularModel_not_realizes"}[`VariationalExamples.singularModel_not_realizes`]
:::
::::

::::aocm_block "Definition" "9.18" "Natural Lagrangian" "paper-9-18"
Let $`Q` be a configuration manifold and $`g` a mass metric on $`Q`,
$`B\subseteq\mathbb R\times Q` open, $`U\in C^\infty(B,\mathbb R)`, and
$`D\subseteq\mathcal E_Q` an evolution domain such that $`(t,q)\in B` for every
$`(t,(q,v_q))\in D`.
The _natural Lagrangian determined by $`(g,U)` on $`D`_ is


$$`L_{g,U}\bigl((t,(q,v_q))\bigr)
 :=\tfrac12 g_q(v_q,v_q)-U\bigl((t,q)\bigr).`



:::aocm_links
[Paper, p. 58](/../output/pdf/aocm.pdf#page=58) · {bpref "lean:AOCM.MassMetric.naturalLagrangianOn"}[`MassMetric.naturalLagrangianOn`] · {bpref "lean:AOCM.MassMetric.naturalLagrangianOn_restrict_full"}[`MassMetric.naturalLagrangianOn_restrict_full`]
:::
::::

::::aocm_block "Proposition" "9.19" "Regularity of a natural Lagrangian" "paper-9-19"
Let $`Q` be a configuration manifold, $`g` a mass metric on $`Q`,
$`B\subseteq\mathbb R\times Q` open, and $`U\in C^\infty(B,\mathbb R)`.
Let $`D\subseteq\mathcal E_Q` be an evolution domain with
$`(t,q)\in B` for every $`(t,(q,v_q))\in D`, and put $`L:=L_{g,U}`.
Then $`L` is regular.

:::aocm_links
[Paper, p. 58](/../output/pdf/aocm.pdf#page=58) · {bpref "lean:AOCM.MassMetric.naturalOn_velocityHessian"}[`MassMetric.naturalOn_velocityHessian`] · {bpref "lean:AOCM.MassMetric.naturalOn_regular"}[`MassMetric.naturalOn_regular`]
:::
::::

:::aocm_proof
For $`z=(t,(q,v_q))\in D`, fiber differentiation gives
$`W_{L}(z)=g_q`. A mass metric is positive definite,
so its associated map $`g_q^\flat:T_qQ\to T_q^*Q` is invertible.
:::

::::aocm_block "Theorem" "9.20" "Newtonian–Lagrangian correspondence (natural systems)" "paper-9-20"
Let $`Q` be a configuration manifold, $`g` a mass metric on $`Q`,
$`B\subseteq\mathbb R\times Q` open, and $`U\in C^\infty(B,\mathbb R)`.
Let $`D\subseteq\mathcal E_Q` be an evolution domain with
$`(t,q)\in B` for every $`(t,(q,v_q))\in D`, and put $`L:=L_{g,U}`.
Set $`F((t,(q,v_q))):=-d_QU((t,q))` and


$$`\mathcal M_F:=(Q,D,g,\nabla^g,F),\qquad
\mathcal M_L:=(Q,D,L).`


Then, for every nonempty open interval $`I\subseteq\mathbb R`,


$$`\operatorname{Mot}_{\mathcal M_L}(I)=\operatorname{Mot}_{\mathcal M_F}(I).`



:::aocm_links
[Paper, p. 58](/../output/pdf/aocm.pdf#page=58) · {bpref "lean:AOCM.MassMetric.naturalOn_stationary_iff_Newton"}[`MassMetric.naturalOn_stationary_iff_Newton`] · {bpref "lean:AOCM.MassMetric.naturalOn_motion_iff"}[`MassMetric.naturalOn_motion_iff`]
:::
::::

:::aocm_proof
Let $`\gamma\in\operatorname{Adm}_D(I)`. In an induced state chart,
write $`\xi=\varphi\circ\gamma` and
$`L_\varphi=\tfrac12\sum_{j,k}g_{jk}u^ju^k-U`.
The Euler–Lagrange residual is


$$`\begin{aligned}
\frac{d}{dt}L_{\varphi,u^i}-L_{\varphi,x^i}
&=\sum_jg_{ij}\ddot\xi^j
 +\sum_{j,k}\left(\partial_kg_{ij}-\tfrac12\partial_ig_{jk}\right)
   \dot\xi^j\dot\xi^k+\partial_iU\\
&=\sum_jg_{ij}(A_{\nabla^g,\gamma})^j+\partial_iU.
\end{aligned}`


Symmetrizing the coefficient of $`\dot\xi^j\dot\xi^k` gives the
Levi–Civita coefficients. Thus the Euler–Lagrange criterion is
exactly the Newtonian principle for $`(g,\nabla^g,F)`.
:::

::::aocm_block "Proposition" "9.21" "Natural systems: equality of evolution models" "paper-9-21"
Let $`Q` be a configuration manifold, $`g` a mass metric on $`Q`,
$`B\subseteq\mathbb R\times Q` open, and $`U\in C^\infty(B,\mathbb R)`.
Let $`D\subseteq\mathcal E_Q` be an evolution domain with
$`(t,q)\in B` for every $`(t,(q,v_q))\in D`, and put $`L:=L_{g,U}`.
Set $`F((t,(q,v_q))):=-d_QU((t,q))`,
$`\mathcal M_F:=(Q,D,g,\nabla^g,F)`, and
$`\mathcal M_L:=(Q,D,L)`. Then


$$`\mathscr E_{\mathcal M_L}=\mathscr E_{\mathcal M_F}.`



:::aocm_links
[Paper, p. 59](/../output/pdf/aocm.pdf#page=59) · {bpref "lean:AOCM.MassMetric.naturalOn_evolutionModel_eq"}[`MassMetric.naturalOn_evolutionModel_eq`]
:::
::::

:::aocm_proof
Proposition [9.19](/chapter-9/#paper-9-19) supplies Lagrangian regularity.
Theorem [9.20](/chapter-9/#paper-9-20) identifies the native motions.
Both realizations use the same time–state lift, so
Proposition [2.21](/chapter-2/#paper-2-21) identifies their fields.
:::

:::aocm_block "Remark" "" "" ""
This correspondence uses the metric's Levi–Civita connection and a
potential force. An independently supplied reference connection or an
arbitrary velocity-dependent force does not satisfy these hypotheses
merely because it defines a Newtonian model. This is the natural-system
specialization of the established Lagrangian construction
([Marsden and Ratiu 1999](/references/#cite-marsden1999introduction), Sections 7.3 and 7.5).
:::

# Momentum and energy
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "9.22" "Cyclic coordinate" "paper-9-22"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, $`L\in C^\infty(D,\mathbb R)`,
$`\varphi:\mathcal U\to\mathcal V\subseteq\mathbb R^n` a chart of $`Q`,
and $`i\in\{1,\ldots,n\}`. Put $`L_\varphi:=L\circ\widehat\varphi^{-1}`.
The coordinate $`x^i` is _cyclic for $`L` in $`\varphi`_
if and only if


$$`\forall\widehat z\in\widehat D_\varphi,\qquad
\partial_{x^i}L_\varphi(\widehat z)=0.`



:::aocm_links
[Paper, p. 59](/../output/pdf/aocm.pdf#page=59) · {bpref "lean:AOCM.Lagrangian.IsCyclic"}[`Lagrangian.IsCyclic`]
:::
::::

::::aocm_block "Proposition" "9.23" "Cyclic coordinate: conserved canonical momentum" "paper-9-23"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, $`L\in C^\infty(D,\mathbb R)`, and
$`\gamma\in\operatorname{Adm}_D(I)` stationary for $`L`.
Let $`\varphi:\mathcal U\to\mathcal V\subseteq\mathbb R^n` be a chart,
$`J\subseteq I` a nonempty open interval with $`\gamma(J)\subseteq\mathcal U`,
and $`i\in\{1,\ldots,n\}`. If $`x^i` is cyclic for $`L` in $`\varphi`, then


$$`\forall s,t\in J,\qquad
p_L(\ell_\gamma(s))[\partial_{x^i}|_{\gamma(s)}]
=p_L(\ell_\gamma(t))[\partial_{x^i}|_{\gamma(t)}].`



:::aocm_links
[Paper, p. 59](/../output/pdf/aocm.pdf#page=59) · {bpref "lean:AOCM.Lagrangian.cyclic_momentum_constant"}[`Lagrangian.cyclic_momentum_constant`] · {bpref "lean:AOCM.Lagrangian.momentum_coordinateVector"}[`Lagrangian.momentum_coordinateVector`] · {bpref "lean:AOCM.Lagrangian.cyclic_momentum_constantOn"}[`Lagrangian.cyclic_momentum_constantOn`]
:::
::::

:::aocm_proof
Put $`\xi:=\varphi\circ(\gamma|_J)` and
$`L_\varphi:=L\circ\widehat\varphi^{-1}`. The displayed pairing is
$`L_{\varphi,u^i}((t,(\xi(t),\dot\xi(t))))`.
Its derivative is $`L_{\varphi,x^i}=0` by
Theorem [9.12](/chapter-9/#paper-9-12).
:::

::::aocm_block "Definition" "9.24" "Lagrangian energy" "paper-9-24"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`L\in C^\infty(D,\mathbb R)`.
Its _Lagrangian energy_ is


$$`E_L:D\to\mathbb R,\qquad
E_L\bigl((t,(q,v_q))\bigr)
:=p_L\bigl((t,(q,v_q))\bigr)[v_q]-L\bigl((t,(q,v_q))\bigr).`



:::aocm_links
[Paper, p. 59](/../output/pdf/aocm.pdf#page=59) · {bpref "lean:AOCM.Lagrangian.energy"}[`Lagrangian.energy`]
:::
::::

::::aocm_block "Proposition" "9.25" "Lagrangian-energy balance" "paper-9-25"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q` an evolution domain, $`L\in C^\infty(D,\mathbb R)`, and let $`\gamma\in\operatorname{Adm}_D(I)`
be stationary for $`L`.
Then, for every $`t\in I`,


$$`\frac{d}{dt}(E_{L}\circ\ell_\gamma)(t)
 =-\partial_t L(\ell_\gamma(t)).`



:::aocm_links
[Paper, p. 59](/../output/pdf/aocm.pdf#page=59) · {bpref "lean:AOCM.Lagrangian.energy_balance"}[`Lagrangian.energy_balance`] · {bpref "lean:AOCM.Lagrangian.energy_inChart"}[`Lagrangian.energy_inChart`] · {bpref "lean:AOCM.Lagrangian.timeDerivative_inChart"}[`Lagrangian.timeDerivative_inChart`] · {bpref "lean:AOCM.Lagrangian.coordinateMomentum_history_rate"}[`Lagrangian.coordinateMomentum_history_rate`] · {bpref "lean:AOCM.ConfigurationChart.extendedStateHistory_deriv_components"}[`ConfigurationChart.extendedStateHistory_deriv_components`]
:::
::::

:::aocm_proof
Choose a chart $`\varphi:\mathcal U\to\mathcal V` and an interval
$`J\subseteq I` with $`\gamma(J)\subseteq\mathcal U`.
Put $`L_\varphi:=L\circ\widehat\varphi^{-1}`,
$`\xi:=\varphi\circ(\gamma|_J)`, and
$`\varpi_i(t):=L_{\varphi,u^i}((t,(\xi(t),\dot\xi(t))))` for $`t\in J`.
Differentiating $`E_{L}\circ\ell_\gamma=\sum_i\varpi_i\dot\xi^i-L_\varphi`
cancels the terms $`\varpi_i\ddot\xi^i`. Here $`L_\varphi` and its
derivatives are evaluated along the coordinate history.
The remaining terms are
$`\sum_i(\dot\varpi_i-L_{\varphi,x^i})\dot\xi^i-L_{\varphi,t}`.
The Euler–Lagrange equations cancel the sum.
:::

::::aocm_block "Proposition" "9.26" "Natural Lagrangian energy: mechanical energy" "paper-9-26"
Let $`Q` be a configuration manifold, $`g` a mass metric on $`Q`,
$`B\subseteq\mathbb R\times Q` open, and $`U\in C^\infty(B,\mathbb R)`.
Let $`D\subseteq\mathcal E_Q` be an evolution domain with
$`(t,q)\in B` for every $`(t,(q,v_q))\in D`, and put $`L:=L_{g,U}`.
For every $`z=(t,(q,v_q))\in D`,


$$`E_{L}(z)=K_g(z)+U((t,q)).`



:::aocm_links
[Paper, p. 60](/../output/pdf/aocm.pdf#page=60) · {bpref "lean:AOCM.MassMetric.naturalOn_energy"}[`MassMetric.naturalOn_energy`]
:::
::::

:::aocm_proof
Fix $`z=(t,(q,v_q))\in D`. Fiber differentiation gives
$`p_{L}(z)=g_q^\flat(v_q)`, so $`p_{L}(z)[v_q]=2K_g(z)`.
Consequently,


$$`E_{L}(z)=p_{L}(z)[v_q]-L(z)
      =2K_g(z)-\bigl(K_g(z)-U((t,q))\bigr).`


:::

::::aocm_block "Example" "" "Caldirola–Kanai oscillator: energy distinctions" "paper-9-ex2"
Let $`Q=\mathbb R`, $`D=\mathbb R\times T\mathbb R`, and $`m,k,\beta>0`.
Under the Cartesian identification $`T\mathbb R\cong\mathbb R^2`, set


$$`L((t,(x,u)))=e^{\beta t}\left(\tfrac12mu^2-\tfrac12kx^2\right).`


Let $`\gamma\in\operatorname{Adm}_D(I)` be stationary for $`L`, and
let $`\xi:I\to\mathbb R` be its Cartesian coordinate history.
The Hessian is $`me^{\beta t}>0`, and the Euler–Lagrange equation is
$`m\ddot\xi+m\beta\dot\xi+k\xi=0`.
For the constant-mass Newtonian model with force component
$`-m\beta u-kx`, define
$`E_{\rm mech}(z):=\tfrac12mu^2+\tfrac12kx^2` at
$`z=(t,(x,u))\in D`. Then


$$`E_{L}(z)=e^{\beta t}E_{\rm mech}(z).`


Indeed, $`p_{L}(z)` has scalar component $`me^{\beta t}u`, and substitution
in Definition [9.24](/chapter-9/#paper-9-24) gives the displayed energy.
This is the Lagrangian corresponding to Kanai's
Hamiltonian ([Kanai 1948](/references/#cite-kanai1948), pp. 440–441).

:::aocm_links
[Paper, p. 60](/../output/pdf/aocm.pdf#page=60) · {bpref "lean:AOCM.VariationalExamples.caldirola_kanai"}[`VariationalExamples.caldirola_kanai`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.lagrangian_apply"}[`VariationalExamples.CaldirolaKanai.lagrangian_apply`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.momentum"}[`VariationalExamples.CaldirolaKanai.momentum`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.hessian"}[`VariationalExamples.CaldirolaKanai.hessian`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.regular"}[`VariationalExamples.CaldirolaKanai.regular`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.energy"}[`VariationalExamples.CaldirolaKanai.energy`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.stationary"}[`VariationalExamples.CaldirolaKanai.stationary`] · {bpref "lean:AOCM.VariationalExamples.CaldirolaKanai.mechanicalEnergy_decay"}[`VariationalExamples.CaldirolaKanai.mechanicalEnergy_decay`]
:::
::::

# Boundary terms
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Proposition" "9.27" "Lagrangian boundary-term freedom" "paper-9-27"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q` an evolution domain and $`L\in C^\infty(D,\mathbb R)`, let
$`\chi\in C^\infty(\mathbb R\times Q,\mathbb R)`, and define


$$`\widetilde {L}((t,(q,v_q)))
 :=L((t,(q,v_q)))+\partial_t\chi((t,q))+d_Q\chi((t,q))[v_q]
 \qquad((t,(q,v_q))\in D).`


Then, for every nonempty open interval $`I\subseteq\mathbb R` and every
$`\gamma\in\operatorname{Adm}_D(I)`,


$$`\gamma\text{ is stationary for }L
\quad\Longleftrightarrow\quad
\gamma\text{ is stationary for }\widetilde {L}.`



:::aocm_links
[Paper, p. 60](/../output/pdf/aocm.pdf#page=60) · {bpref "lean:AOCM.Lagrangian.boundary_stationary"}[`Lagrangian.boundary_stationary`]
:::
::::

:::aocm_proof
For $`[a,b]\subset I`, $`a<b`, the chain rule gives


$$`\mathcal A_{\widetilde L,[a,b]}[\gamma|_{[a,b]}]
-\mathcal A_{L,[a,b]}[\gamma|_{[a,b]}]
=\chi((b,\gamma(b)))-\chi((a,\gamma(a))).`


The right-hand side is constant under admissible fixed-endpoint
variations. Thus the first variations agree.
:::

::::aocm_block "Proposition" "9.28" "Lagrangian boundary term: canonical momentum" "paper-9-28"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q` an evolution domain,
$`L\in C^\infty(D,\mathbb R)`, and $`\chi\in C^\infty(\mathbb R\times Q,\mathbb R)`.
Put


$$`\widetilde{L}((t,(q,v_q)))
:=L((t,(q,v_q)))+\partial_t\chi((t,q))+d_Q\chi((t,q))[v_q].`


Then, for every $`z=(t,(q,v_q))\in D`,


$$`p_{\widetilde{L}}(z)=p_{L}(z)+d_Q\chi((t,q)).`



:::aocm_links
[Paper, p. 61](/../output/pdf/aocm.pdf#page=61) · {bpref "lean:AOCM.Lagrangian.boundary_momentum"}[`Lagrangian.boundary_momentum`]
:::
::::

:::aocm_proof
Differentiate the defining formula once in the velocity variable.
:::

::::aocm_block "Proposition" "9.29" "Lagrangian boundary term: velocity Hessian" "paper-9-29"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q` an evolution domain,
$`L\in C^\infty(D,\mathbb R)`, and $`\chi\in C^\infty(\mathbb R\times Q,\mathbb R)`.
Put


$$`\widetilde{L}((t,(q,v_q)))
:=L((t,(q,v_q)))+\partial_t\chi((t,q))+d_Q\chi((t,q))[v_q].`


Then $`W_{\widetilde{L}}=W_{L}` on $`D`.

:::aocm_links
[Paper, p. 61](/../output/pdf/aocm.pdf#page=61) · {bpref "lean:AOCM.Lagrangian.boundary_velocityHessian"}[`Lagrangian.boundary_velocityHessian`]
:::
::::

:::aocm_proof
The added term is affine in velocity; its second fiber derivative vanishes.
:::

::::aocm_block "Proposition" "9.30" "Lagrangian boundary term: energy" "paper-9-30"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q` an evolution domain,
$`L\in C^\infty(D,\mathbb R)`, and $`\chi\in C^\infty(\mathbb R\times Q,\mathbb R)`.
Put


$$`\widetilde{L}((t,(q,v_q)))
:=L((t,(q,v_q)))+\partial_t\chi((t,q))+d_Q\chi((t,q))[v_q].`


Then, for every $`z=(t,(q,v_q))\in D`,


$$`E_{\widetilde{L}}(z)=E_{L}(z)-\partial_t\chi((t,q)).`



:::aocm_links
[Paper, p. 61](/../output/pdf/aocm.pdf#page=61) · {bpref "lean:AOCM.Lagrangian.boundary_energy"}[`Lagrangian.boundary_energy`]
:::
::::

:::aocm_proof
Substitute Proposition [9.28](/chapter-9/#paper-9-28) into the energy
definition. The two terms $`d_Q\chi((t,q))[v_q]` cancel.
:::

:::aocm_block "Remark" "" "" ""
Canonical momentum and Lagrangian energy depend on the chosen
Lagrangian representative, even when its stationary histories do not.
These transformations do not identify
these quantities with measured mechanical momentum or energy without
further structure.
:::

:::aocm_block "Remark" "" "" ""
Invariance of the motion equation need not mean strict invariance of
its Lagrangian: the latter may change by a total time derivative.
L\'evy-Leblond's free-particle analysis makes this distinction explicit
([Lévy-Leblond 1969](/references/#cite-levyleblond1969), pp. 64–65). The boundary-term freedom is standard
variational analysis ([Tong ](/references/#cite-tongdynamics), Section 2.3.3).
:::
